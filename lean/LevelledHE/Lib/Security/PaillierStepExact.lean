module

public import LevelledHE.Lib.Security.PaillierStepPatch
public import LevelledHE.Lib.Security.PaillierStepFactor
public import LevelledHE.Lib.SecureAlt.ExactSamplers
import LevelledHE.Sanity.Chain

/-! Exact law of the Paillier simulator with one ciphertext omitted. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepExact.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Probability Cslib.Crypto LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

/-- The fixed template returned on prime exhaustion. -/
def exhaustedPaillierView (t : ℕ) : View :=
  ⟨.modulus 0, .zero, List.replicate (4 * t) false⟩

/-- The modulus table drawn by a simulator that has been given the modulus at the selected place. -/
noncomputable def drawTemplateTable (P : SchemeParams) (v L : ℕ) (s : PaillierSlot) :
    DrawComp (List (Option (ℕ × ℕ)) × List (List (Option (ℕ × ℕ)))) :=
  drawModulusTable L P.Gamma (paillierModulusPlace P s) (drawModulus P.t v) (pure (some (0, 0)))

/-- Sample the view with the selected ciphertext replaced by its plaintext. -/
noncomputable def drawPaillierTemplate (P : SchemeParams) (v L : ℕ) (b : Bool)
    (s : PaillierSlot) (N : ℕ) : DrawComp View := do
  let raw ← drawTemplateTable P v L s
  match collectModulusTable raw with
  | none => pure (exhaustedPaillierView P.t)
  | some table =>
    let pub := readModulusTable table.1 table.2 (paillierModulusPlace P s) N
    let priv := rawTableModulus table.1 table.2
    drawPaillierBody P L b (s.index P) pub priv (paillierCipherRule P s (fun _ m => pure m))

/-- The uniform Paillier challenge unit, used as a randomizer or sent unchanged. -/
def paillierResponse (N : ℕ) (real : Bool) (u : (ZMod (N ^ 2))ˣ) (m : ℕ) : ℕ :=
  if real then (encrypt N (m : ℤ) (u : ZMod (N ^ 2))).val else (u : ZMod (N ^ 2)).val

/-- The Paillier challenge law retaining the simulator's typed view as auxiliary data. -/
noncomputable def paillierTemplateLaw (t : ℕ) (b : Bool) (s : PaillierSlot) (real : Bool)
    (sim : ℕ → PMF View) : PMF (ℕ × View × ℕ) :=
  (dcrModulusLaw t).bind fun D =>
    (sim D.modulus).bind fun tmpl =>
      (PMF.uniformOfFintype (ZMod (D.modulus ^ 2))ˣ).map fun u =>
        (D.modulus, tmpl, paillierResponse D.modulus real u (readPaillierPlaintext s D.modulus b tmpl))

private theorem drawPaillierBody_uniform_paillier (hSamplers : Statements.lem_samplers)
    (P : SchemeParams) (L : ℕ) (b : Bool) (s : PaillierSlot) (hs : s.Valid P L)
    (real : Bool) (N : ℕ) [NeZero (N ^ 2)] (hN : IsModulus P.t N)
    (table : List (ℕ × ℕ) × List (List (ℕ × ℕ))) :
    let pub := readModulusTable table.1 table.2 (paillierModulusPlace P s) N
    let priv := rawTableModulus table.1 table.2
    let template := drawPaillierBody P L b (s.index P) pub priv (paillierCipherRule P s (fun _ m => pure m))
    DrawComp.exactEval (drawPaillierBody P L b (s.index P) pub priv
      (paillierCipherRule P s (fun M m => drawHybridEncrypt real P.t M (m : ℤ)))) =
      (DrawComp.exactEval template).bind fun tmpl =>
        (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map fun u =>
          insertPaillierCiphertext s P.t
            (paillierResponse N real u (readPaillierPlaintext s N b tmpl)) tmpl := by
  dsimp only
  let pub := readModulusTable table.1 table.2 (paillierModulusPlace P s) N
  let priv := rawTableModulus table.1 table.2
  let o := fun q : SamplerRequest => q.sampler.exact
  let template := drawPaillierBody P L b (s.index P) pub priv (paillierCipherRule P s (fun _ m => pure m))
  let U := PMF.uniformOfFintype (ZMod (N ^ 2))ˣ
  have hpub : pub (paillierModulusPlace P s) = N := by simp [pub, readModulusTable]
  have hselected (m : ℕ) :
      OracleComp.evalWith o (drawHybridEncrypt real P.t (pub (paillierModulusPlace P s)) (m : ℤ)) =
        U.bind (fun u => OracleComp.evalWith o (pure (paillierResponse N real u m) : DrawComp ℕ)) := by
    rw [hpub]
    simp only [OracleComp.evalWith_pure]
    change DrawComp.exactEval (drawHybridEncrypt real P.t N (m : ℤ)) = _
    cases real with
    | false =>
      simpa only [drawHybridEncrypt, Bool.false_eq_true, ite_false, U, paillierResponse, PMF.map, Function.comp_def] using
        exactEval_drawUnit_eq_uniform hSamplers P.t N hN
    | true =>
      simpa only [drawHybridEncrypt, ite_true, U, paillierResponse, PMF.map, Function.comp_def] using
        exactEval_drawEncrypt_eq_uniform hSamplers P.t N hN (m : ℤ)
  change OracleComp.evalWith o (drawPaillierBody P L b (s.index P) pub priv _) =
    (OracleComp.evalWith o template).bind fun tmpl => U.map _
  rw [evalWith_drawPaillierBody_factor o P L b s hs pub priv U _
    (fun u _ m => pure (paillierResponse N real u m)) hselected]
  simp only [PMF.map, Function.comp_def, PMF.bind_comm (OracleComp.evalWith o template) U]
  apply congrArg U.bind
  funext u
  have he (tmpl : View) :
      insertPaillierCiphertext s P.t (paillierResponse N real u (readPaillierPlaintext s N b tmpl)) tmpl =
        mapPaillierCiphertext s P.t (paillierResponse N real u (halfTurn (pub (.boundary 0)) b))
          (paillierResponse N real u) tmpl := by
    rw [insertPaillierCiphertext_read]
    cases s with
    | challenge =>
      have h : pub (.boundary 0) = N := hpub
      rw [h]
    | keyBit i j => cases hv : tmpl.evk <;> simp only [mapPaillierCiphertext, hv]
    | monomial i h j => cases hv : tmpl.evk <;> simp only [mapPaillierCiphertext, hv]
  simp only [he]
  change _ = (OracleComp.evalWith o template).map _
  rw [← OracleComp.evalWith_map]
  exact congrArg (OracleComp.evalWith o)
    (drawPaillierBody_map_cipherReturning P L b (s.index P) s pub priv (paillierResponse N real u)).symm

private theorem chainHybrid_eq_collect (S : LevelledSetup) (n L : ℕ) (b : Bool) (cut : ℕ)
    (hTests : S.Tests n) (s : ModulusPlace) :
    chainHybrid S n L b cut = (do
      let P := S.prm n
      let p := drawModulus P.t (logLam n)
      let raw ← drawModulusTable L P.Gamma s p p
      match collectModulusTable raw with
      | none => pure (exhaustedPaillierView P.t)
      | some table =>
        let values := rawTableModulus table.1 table.2
        drawPaillierBody P L b cut values values (ordinaryCipherRule P cut)) := by
  rw [chainHybrid_eq_drawPaillierBody]
  simp only [ite_eq_left hTests, drawModulusTable_same, bind_assoc, pure_bind]
  congr 1
  funext bnd
  congr 1
  funext inn
  cases hb : bnd.mapM id <;> cases hi : inn.mapM (·.mapM id) <;>
    simp [collectModulusTable, hb, hi, exhaustedPaillierView]

/-- After reinserting the Paillier response, the simulator gives exactly the adjacent chain law. -/
theorem chainHybrid_exact_paillierTemplate (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n L : ℕ) (b : Bool) (s : PaillierSlot)
    (hTests : S.Tests n) (hs : s.Valid (S.prm n) L) (real : Bool)
    (hD : ∀ D ∈ (dcrModulusLaw (S.prm n).t).support, IsModulus (S.prm n).t D.modulus)
    (hm : DrawComp.exactEval (drawModulus (S.prm n).t (logLam n)) =
      (dcrModulusLaw (S.prm n).t).map (fun d => some d.val)) :
    let P := S.prm n
    let cut := s.index P + (if real then 1 else 0)
    DrawComp.exactEval (chainHybrid S n L b cut) =
      (paillierTemplateLaw P.t b s real
        (fun N => DrawComp.exactEval (drawPaillierTemplate P (logLam n) L b s N))).map
          (fun input => insertPaillierCiphertext s P.t input.2.2 input.2.1) := by
  dsimp only
  let P := S.prm n
  let p := drawModulus P.t (logLam n)
  let loc := paillierModulusPlace P s
  let cut := s.index P + (if real then 1 else 0)
  let o := fun q : SamplerRequest => q.sampler.exact
  let base := drawTemplateTable P (logLam n) L s
  rw [chainHybrid_eq_collect S n L b cut hTests loc]
  have htable :
      OracleComp.evalWith o (drawModulusTable L P.Gamma loc p p) =
        (dcrModulusLaw P.t).bind fun D =>
          OracleComp.evalWith o (drawModulusTable L P.Gamma loc p (pure (some D.val))) := by
    apply evalWith_drawModulusTable_factor
    change DrawComp.exactEval (drawModulus (S.prm n).t (logLam n)) = _
    simp only [hm, OracleComp.evalWith_pure, PMF.map, Function.comp_def]
    rfl
  simp only [DrawComp.exactEval, exactRun, paillierTemplateLaw, OracleComp.evalWith_bind,
    PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (OracleComp.evalWith o (drawModulusTable L P.Gamma loc p p)).bind _ = _
  rw [htable, PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro D hDs
  have hpatch :
      updateModulusTable loc (Option.map (fun _ => D.val)) <$> base =
        drawModulusTable L P.Gamma loc p (pure (some D.val)) := by
    change updateModulusTable loc (Option.map (fun _ => D.val)) <$>
      drawModulusTable L P.Gamma loc p (pure (some (0, 0))) = _
    rw [updateModulusTable_draw, map_pure]
    rfl
  rw [← hpatch, OracleComp.evalWith_map, PMF.bind_map]
  simp only [drawPaillierTemplate, OracleComp.evalWith_bind, PMF.bind_bind]
  change (OracleComp.evalWith o base).bind _ = (OracleComp.evalWith o base).bind _
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro raw hraw
  simp only [Function.comp_def, collectModulusTable_update]
  cases hCollect : collectModulusTable raw with
  | none =>
    change OracleComp.evalWith o (pure (exhaustedPaillierView P.t) : DrawComp View) = _
    simp only [OracleComp.evalWith_pure, PMF.pure_bind, insertPaillierCiphertext, mapPaillierCiphertext,
      exhaustedPaillierView]
    exact (PMF.map_const _ _).symm
  | some table =>
    have hShape := supportWith_drawModulusTable_shape
      (Sanity.Chain.mem_supportWith_of_exactEval (P := base) hraw)
    have hLoc := paillierModulusPlace_inTable P hs (collectedModulusTable_shape hCollect hShape)
    have hPublic := rawTableModulus_update loc D.val table hLoc
    let pub := readModulusTable table.1 table.2 loc D.modulus
    let priv := rawTableModulus table.1 table.2
    let upd := updateModulusTable loc (fun _ => D.val) table
    change OracleComp.evalWith o (drawPaillierBody P L b cut
      (rawTableModulus upd.1 upd.2) (rawTableModulus upd.1 upd.2) (ordinaryCipherRule P cut)) = _
    nth_rw 1 [hPublic]
    have hPriv : ∀ place, place ≠ loc → rawTableModulus upd.1 upd.2 place = priv place :=
      fun _ hp => rawTableModulus_update_other loc D.val table hLoc hp
    change OracleComp.evalWith o (drawPaillierBody P L b cut pub
      (rawTableModulus upd.1 upd.2) (ordinaryCipherRule P cut)) = _
    rw [drawPaillierBody_adjacent P L b s hs real,
      drawPaillierBody_erase_private P L b s hs pub _ priv _ hPriv]
    exact drawPaillierBody_uniform_paillier hSamplers P L b s hs real D.modulus (hD D hDs) table

end LevelledHE.Lib.Security

end
