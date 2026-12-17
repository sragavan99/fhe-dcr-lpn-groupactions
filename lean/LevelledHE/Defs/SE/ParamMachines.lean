module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Defs.SE.Params
public import LevelledHE.Lib.TransitionAlt.ChecksumMachine

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- The finite setup data, including the test verdict and the binomial dictionary count.
The precision bounds are determined by `Nstar`, `Kstar`, `J` and `B0`. -/
structure ParamTable where
  testsPass : Bool
  v : ℕ
  t : ℕ
  ell : ℕ
  Nstar : ℕ
  y : ℕ
  Kstar : ℕ
  B : ℕ
  Plist : List ℕ
  K : ℕ
  Q : ℕ
  T : ℕ
  y' : ℕ
  Rlist : List ℕ
  f : ℕ
  Lambda : ℕ
  Gamma : ℕ
  H : ℕ
  B0 : ℕ
  Xi : ℕ
  A : ℕ
  W : List ℕ
  d : ℕ
  J : ℕ
  nu : ℕ

/-- The machine encoding of the depth-independent parameter data. -/
enc_structure encSEParamTable : ParamTable where
  testsPass : encBool,
  v : encNat,
  t : encNat,
  ell : encNat,
  Nstar : encNat,
  y : encNat,
  Kstar : encNat,
  B : encNat,
  Plist : (encList encNat),
  K : encNat,
  Q : encNat,
  T : encNat,
  y' : encNat,
  Rlist : (encList encNat),
  f : encNat,
  Lambda : encNat,
  Gamma : encNat,
  H : encNat,
  B0 : encNat,
  Xi : encNat,
  A : encNat,
  W : (encList encNat),
  d : encNat,
  J : encNat,
  nu : encNat

/-- The table given unary `v`. The half widths `W_r` follow the small-prime list. -/
def paramTableAtV (v : ℕ) : ParamTable :=
  let p := paramsAtV v
  { testsPass := decide (SetupTestsOn p)
    v := v
    t := p.t
    ell := p.ell
    Nstar := p.Nstar
    y := p.y
    Kstar := p.Kstar
    B := p.B
    Plist := p.Plist
    K := p.K
    Q := p.Q
    T := p.T
    y' := p.y'
    Rlist := p.Rlist
    f := p.f
    Lambda := p.Lambda
    Gamma := p.Gamma
    H := p.H
    B0 := p.B0
    Xi := p.Xi
    A := p.A
    W := p.Rlist.map p.W
    d := p.d
    J := p.J
    nu := p.nu }

/-- The parameter-clock clause shared by the two schemes, on unary `v`. -/
def ParamTableTimed (p : Polynomial ℕ) : Prop :=
  LevelledHE.DetTimedOn encUnary encSEParamTable paramTableAtV
    (fun _ : Unit => Set.univ) (fun _ v => p.eval v)

/-- For each CRT prime, the generator and the discrete logarithm table in residue order
`1, …, P-1`. Use the very same generator and logarithm as in the checksum. -/
def primeLogTables (v : ℕ) : List (ℕ × ℕ × List ℕ) :=
  (paramsAtV v).Plist.map fun P =>
    (P, LevelledHE.Lib.TransitionAlt.leastGeneratorNat P,
      (List.range' 1 (P - 1)).map (LevelledHE.Lib.TransitionAlt.dlogNat P))

/-- Binary naturals and framed lists for the logarithm tables. -/
abbrev encPrimeLogTables : List (ℕ × ℕ × List ℕ) ↪ List Bool :=
  encList (encProd encNat (encProd encNat (encList encNat)))

end LevelledHE.SE

end
