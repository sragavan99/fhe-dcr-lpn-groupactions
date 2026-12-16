module

public import LevelledHE.Lib.GInfraAlt.GateSparse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-! # Polynomial-time operations on the sparse gate representation -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- A fold of sparse coefficient updates with a bound on framed accumulator size. -/
def sparseAccumulate {R : Type} [Zero R] [Add R] [DecidableEq R]
    (enc : R ↪ List Bool) (cap : ℕ) (reduce : R → R) (init terms : Sparse R) : Sparse R :=
  terms.foldl (fun state entry => capUpdate (encSparse enc) cap state
    (sparseAddTerm reduce state entry.1 entry.2)) init

theorem polyTime_sparseAccumulate {P R : Type} [Zero R] [Add R] [DecidableEq R]
    (enc : R ↪ List Bool) (encP : P ↪ List Bool) (reduce : P → R → R)
    (hzero : ComputableInPolyTime (fun a : R => decide (a = 0)) enc encBool)
    (hadd : ComputableInPolyTime (fun a : R × R => a.1 + a.2) (encProd enc enc) enc)
    (hreduce : ComputableInPolyTime (fun a : P × R => reduce a.1 a.2) (encProd encP enc) enc) :
    ComputableInPolyTime (fun x : (P × ℕ) × Sparse R × Sparse R =>
      sparseAccumulate enc x.1.2 (reduce x.1.1) x.2.1 x.2.2)
      (encProd (encProd encP encUnary) (encProd (encSparse enc) (encSparse enc))) (encSparse enc) := by
  have hpar := fst (encProd encP encUnary) (encProd (encSparse enc) (encSparse enc))
  have htables := snd (encProd encP encUnary) (encProd (encSparse enc) (encSparse enc))
  exact polyTime_cappedFold (step := fun p s e => sparseAddTerm (reduce p) s e.1 e.2)
    hpar.fst' hpar.snd' htables.snd' htables.fst' 
    (polyTime_sparseAddTerm enc encP reduce hzero hadd hreduce)

theorem sparseAccumulate_toList {R : Type} [Zero R] [Add R] [DecidableEq R]
    (enc : R ↪ List Bool) (cap : ℕ) (reduce : R → R)
    (P : MultilinearPolynomial R) (terms : Sparse R) (ok : MultilinearPolynomial R → Prop)
    (hinit : ok P) (hsize : ∀ P, ok P → (encSparse enc P.toList).length ≤ cap)
    (hstep : ∀ a ∈ terms, ∀ P, ok P → ok (P.addTerm reduce a.1 a.2)) :
    sparseAccumulate enc cap reduce P.toList terms =
      (terms.foldl (fun p a => p.addTerm reduce a.1 a.2) P).toList := by
  induction terms generalizing P with
  | nil => rfl
  | cons a terms ih =>
    have ha := hstep a List.mem_cons_self P hinit
    simp only [sparseAccumulate, List.foldl_cons, sparseAddTerm_toList, capUpdate,
      ite_eq_left (hsize _ ha)]
    exact ih _ ha (fun entry he => hstep entry (List.mem_cons_of_mem _ he))

theorem sparseAccumulate_length {R : Type} [Zero R] [Add R] [DecidableEq R]
    (enc : R ↪ List Bool) (cap : ℕ) (reduce : R → R) (init terms : Sparse R)
    (hi : (encSparse enc init).length ≤ cap) :
    (encSparse enc (sparseAccumulate enc cap reduce init terms)).length ≤ cap := by
  exact foldl_preserves terms _ (P := fun state => (encSparse enc state).length ≤ cap)
    init hi (fun entry _ state h => by
      unfold capUpdate
      split <;> assumption)

/-- Terms of the square-free product, in row order. Repeated masks are reduced in the fold. -/
def squareFreeProductTerms {R : Type} [Mul R] (p q : Sparse R) : Sparse R :=
  p.flatMap fun a => q.map fun b => (a.1 ||| b.1, a.2 * b.2)

theorem polyTime_squareFreeProductTerms {R : Type} [Mul R] (enc : R ↪ List Bool)
    (hmul : ComputableInPolyTime (fun a : R × R => a.1 * a.2) (encProd enc enc) enc) :
    ComputableInPolyTime (fun p : Sparse R × Sparse R => squareFreeProductTerms p.1 p.2)
      (encProd (encSparse enc) (encSparse enc)) (encSparse enc) := by
  let pair := encProd encNat enc
  have hl := fst pair pair
  have hr := snd pair pair
  have hprod := (binary_or' hl.fst' hr.fst').prod (hmul.comp (hl.snd'.prod hr.snd'))
  exact flatMapWith (mapWith hprod (snd (encSparse enc) pair) (fst (encSparse enc) pair))
    (snd (encSparse enc) (encSparse enc)) (fst (encSparse enc) (encSparse enc))

/-- Product of square-free monomials with coefficient reduction. -/
def sparseMul {R : Type} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (enc : R ↪ List Bool) (cap : ℕ) (reduce : R → R) (p q : Sparse R) : Sparse R :=
  sparseAccumulate enc cap reduce [] (squareFreeProductTerms p q)

private theorem productTerms_fold {R : Type} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (reduce : R → R) (p q : Sparse R) (init : MultilinearPolynomial R) :
    (squareFreeProductTerms p q).foldl (fun a e => a.addTerm reduce e.1 e.2) init =
      p.foldl (fun a e => q.foldl
        (fun z f => z.addTerm reduce (e.1 ||| f.1) (e.2 * f.2)) a) init := by
  induction p generalizing init with
  | nil => rfl
  | cons a p ih =>
    simp only [squareFreeProductTerms, List.flatMap_cons, List.foldl_append, List.foldl_map,
      List.foldl_cons]
    exact ih _

theorem sparseMul_toList {R : Type} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (enc : R ↪ List Bool) (cap : ℕ) (reduce : R → R) (P Q : MultilinearPolynomial R)
    (ok : MultilinearPolynomial R → Prop) (hinit : ok ∅)
    (hsize : ∀ P, ok P → (encSparse enc P.toList).length ≤ cap)
    (hstep : ∀ a ∈ P.toList, ∀ b ∈ Q.toList, ∀ T, ok T →
      ok (T.addTerm reduce (a.1 ||| b.1) (a.2 * b.2))) :
    sparseMul enc cap reduce P.toList Q.toList = (P.mul reduce Q).toList := by
  unfold sparseMul
  rw [show ([] : Sparse R) = (∅ : MultilinearPolynomial R).toList from rfl]
  rw [sparseAccumulate_toList enc cap reduce _ _ ok hinit hsize]
  · rw [productTerms_fold, MultilinearPolynomial.mul, TreeMap.foldl_eq_foldl_toList]
    congr 1
    apply congrArg (fun f => P.toList.foldl f ∅)
    funext T a
    rw [TreeMap.foldl_eq_foldl_toList]
  · intro entry he T hT
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    exact hstep a ha b hb T hT

theorem polyTime_sparseMul {P R : Type} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (enc : R ↪ List Bool) (encP : P ↪ List Bool) (reduce : P → R → R)
    (hzero : ComputableInPolyTime (fun a : R => decide (a = 0)) enc encBool)
    (hadd : ComputableInPolyTime (fun a : R × R => a.1 + a.2) (encProd enc enc) enc)
    (hmul : ComputableInPolyTime (fun a : R × R => a.1 * a.2) (encProd enc enc) enc)
    (hreduce : ComputableInPolyTime (fun a : P × R => reduce a.1 a.2) (encProd encP enc) enc) :
    ComputableInPolyTime (fun x : (P × ℕ) × Sparse R × Sparse R =>
      sparseMul enc x.1.2 (reduce x.1.1) x.2.1 x.2.2)
      (encProd (encProd encP encUnary) (encProd (encSparse enc) (encSparse enc))) (encSparse enc) := by
  have hp := fst (encProd encP encUnary) (encProd (encSparse enc) (encSparse enc))
  have ht := snd (encProd encP encUnary) (encProd (encSparse enc) (encSparse enc))
  exact (polyTime_sparseAccumulate enc encP reduce hzero hadd hreduce).comp
    (hp.prod ((const []).prod ((polyTime_squareFreeProductTerms enc hmul).comp ht)))

/-- Map the stored coefficients and omit the entries that become zero. -/
def sparseMap {R S : Type} [Zero S] [DecidableEq S] (f : R → S) (p : Sparse R) : Sparse S :=
  p.filterMap fun e => let a := f e.2; if a = 0 then none else some (e.1, a)

theorem sparseMap_toList {R S : Type} [Zero S] [DecidableEq S] (f : R → S)
    (P : MultilinearPolynomial R) :
    sparseMap f P.toList = (P.mapCoefficients f).toList := by
  let T := P.filterMap (fun _ a => if f a = 0 then none else some (f a))
  have hT : T.Equiv (P.mapCoefficients f) := by
    apply TreeMap.Equiv.of_forall_constGet?_eq
    intro k
    simp only [T, TreeMap.getElem?_filterMap', getElem?_mapCoefficients]
  rw [← hT.toList_eq]
  simp only [T, TreeMap.toList_filterMap, sparseMap]
  congr 1
  funext e
  split <;> rfl

theorem polyTime_sparseMap {P R S : Type} [Zero S] [DecidableEq S]
    (encP : P ↪ List Bool) (encR : R ↪ List Bool) (encS : S ↪ List Bool) (f : P → R → S)
    (hf : ComputableInPolyTime (fun a : P × R => f a.1 a.2) (encProd encP encR) encS)
    (hz : ComputableInPolyTime (fun a : S => decide (a = 0)) encS encBool) :
    ComputableInPolyTime (fun a : P × Sparse R => sparseMap (f a.1) a.2)
      (encProd encP (encSparse encR)) (encSparse encS) := by
  let e := encProd encNat encR
  let hf' := hf.comp ((fst encP e).prod (snd encP e).snd')
  let hval := (snd encP e).fst'.prod hf'
  have hstep := (hz.comp hf').ite' (const []) (cons' hval (const []))
  refine (flatMapWith hstep (fst encP (encSparse encR)) (snd encP (encSparse encR))).of_enc_eq ?_
  intro a
  apply congrArg (encSparse encS)
  simp only [sparseMap, Function.comp_apply, decide_eq_true_eq]
  induction a.2 with
  | nil => rfl
  | cons entry entries ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    by_cases h : f a.1 entry.2 = 0 <;> simp [h, ih]

end LevelledHE.Lib.GInfraAlt
end
