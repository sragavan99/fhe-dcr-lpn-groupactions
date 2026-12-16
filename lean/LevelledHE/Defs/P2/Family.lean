module

public import LevelledHE.Defs.Adversary
public import LevelledHE.Defs.Samplers
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

/-! # Public group actions and their classical action algorithm -/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Probability Turing.MultiTapeTM
open Cslib.Encoding (encNat encProd)
open scoped ENNReal

/-- A description at bit length `b`, with the generator used to identify the group with
`ZMod order`. The word `pp` below contains the order, point width and base point explicitly,
followed by the family's description data. -/
structure GroupAction (b : ℕ) where
  data : List Bool
  order : ℕ
  orderLower : 2 ^ (b - 1) ≤ order
  orderUpper : order < 2 ^ b
  pointBits : ℕ
  Point : Type
  pointFintype : Fintype Point
  pointEncoding : Point ↪ (Fin pointBits → Bool)
  basePoint : Point
  act : ZMod order → Point → Point
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ g h x, act g (act h x) = act (g + h) x
  act_bijective : ∀ x, Function.Bijective fun g => act g x

namespace GroupAction

variable {b : ℕ} (D : GroupAction b)

instance : NeZero D.order :=
  ⟨(lt_of_lt_of_le (Nat.pow_pos (by decide)) D.orderLower).ne'⟩

instance : Fintype D.Point := D.pointFintype

instance : Nonempty D.Point := ⟨D.basePoint⟩

/-- The additive cyclic group in the public description. Its generator is the class of `1`. -/
abbrev Group := ZMod D.order

/-- A group element written least significant bit first in exactly `b` bits. -/
def groupWord (g : D.Group) : List Bool := List.ofFn fun i : Fin b => g.val.testBit i

/-- A point's canonical word, in the same order as the bits of a point register. -/
def pointWord (x : D.Point) : List Bool := List.ofFn (D.pointEncoding x)

/-- The public word `pp_b` in `def:ga-family`, with the order, width, base point and description
payload framed as in Part I. -/
def pp : List Bool :=
  encProd encNat (encProd encNat (encProd encBits encBits))
    (D.order, D.pointBits, D.pointWord D.basePoint, D.data)

/-- Invert the canonical encoding in the semantic model. The machine itself receives and returns
raw words. -/
noncomputable def pointOfWord (w : List Bool) : Option D.Point := by
  classical
  exact if h : ∃ x : D.Point, D.pointWord x = w then some (Classical.choose h) else none

/-- The capped sampler of `cons:p2-levelled` and `cons:p2-closed`, as a Part I capped sampler.
Each proposal reads `b` fair bits and succeeds below the order. These constructions use
`2 * v^2` for `cap`. -/
noncomputable def groupSampler (cap : ℕ) : CappedSampler ℕ where
  attempt := fairNumber b
  good := (· < D.order)
  decGood := inferInstance
  cap := cap

/-- The capped group draw, returning zero on exhaustion. -/
noncomputable def drawGroup (cap : ℕ) : ProbComp D.Group :=
  (fun a : Option ℕ => (a.getD 0 : D.Group)) <$> (D.groupSampler cap).run

end GroupAction

/-- The input to `Act` contains the public description, the group word, the point word and the
unary precision. The group and point words are given as raw strings. -/
abbrev encActInput : List Bool × List Bool × List Bool × ℕ ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encBits encUnary))

/-- The output of `Act` encodes failure as the empty word and success as `true` followed by the
output word, using the silent option encoding of cslib-frontier. -/
abbrev encActOutput : Option (List Bool) ↪ List Bool := encSilentOption encBits

/-- Read an encoded `Act` result as a raw point word or a failure. -/
def decodeActOutput : List Bool → Option (List Bool)
  | true :: w => some w
  | _ => none

/-- The single classical fair-coin machine for `Act` and its fixed polynomial clock, in the
Part I tape model. -/
structure ActMachine where
  tapes : ℕ
  State : Type
  stateFinite : Finite State
  machine : Turing.MultiTapePTM tapes Bool State
  clock : Polynomial ℕ

namespace ActMachine

/-- The number of tape steps allowed at bit length `b` and precision `e`. -/
def time (M : ActMachine) (b e : ℕ) : ℕ := M.clock.eval (b + e)

/-- The machine run at its clock on the given public description and raw words. -/
noncomputable def runEncoded (M : ActMachine) (b : ℕ) (pp actor point : List Bool) (e : ℕ) :
    ProbComp (List Bool) :=
  M.machine.runClosed (M.time b e) (encActInput (pp, actor, point, e))

/-- `Act` with fresh fair coins, returning a raw word or failure. -/
noncomputable def run (M : ActMachine) (b : ℕ) (pp actor point : List Bool) (e : ℕ) :
    ProbComp (Option (List Bool)) :=
  decodeActOutput <$> M.runEncoded b pp actor point e

/-- The all-coins halting condition of `ComputesInTimeOn`, applied to the given raw input. -/
def HaltsOn (M : ActMachine) (b : ℕ) (pp actor point : List Bool) (e : ℕ) : Prop :=
  ∀ final ∈ (ProbComp.eval (M.machine.runClosedConfigFrom (M.time b e)
    (M.machine.initialConfig (encActInput (pp, actor, point, e))))).support,
    final.tapes.state = none

/-- Run the same `Act` machine on a saved tape, within its clock, as in `def:p2-closed-key`.
The saved string has `time b e` fair bits when drawn by closed key generation. The frontier's
`eval_runClosed_eq_map_coins` relates this replay to the law of the fresh-coin run. -/
def replay (M : ActMachine) (b : ℕ) (pp actor point : List Bool) (e : ℕ) (coins : List Bool) :
    Option (List Bool) :=
  decodeActOutput (M.machine.runClosedCoins (coins.take (M.time b e))
    (encActInput (pp, actor, point, e)))

end ActMachine

/-- `def:ga-family`, paper-v2 prelims.tex at f625dadd. There is a description at each positive bit
length, with polynomial public-word and point lengths and one uniform action machine.
Stronger (L40). At the designated description the clock bounds halting on every well-sized
actor and point word and every coin sequence. The correctness and failure clauses concern
inputs encoding group elements and points of the action. -/
structure ActionFamily where
  description : (b : ℕ) → 0 < b → GroupAction b
  descriptionSize : ∃ P : Polynomial ℕ, ∀ b hb, (description b hb).pp.length ≤ P.eval b
  pointSize : ∃ P : Polynomial ℕ, ∀ b hb, (description b hb).pointBits ≤ P.eval b
  actMachine : ActMachine
  actHalted : ∀ b hb (actor point : List Bool) e,
    actor.length = b → point.length = (description b hb).pointBits → 0 < e →
    actMachine.HaltsOn b (description b hb).pp actor point e
  actSpec : ∀ b hb (g : (description b hb).Group) (x : (description b hb).Point) e, 0 < e →
    let D := description b hb
    let law := ProbComp.eval (actMachine.runEncoded b D.pp (D.groupWord g) (D.pointWord x) e)
    (∀ out ∈ law.support,
        out = encActOutput none ∨ out = encActOutput (some (D.pointWord (D.act g x)))) ∧
      law (encActOutput none) ≤ 1 / (2 : ℝ≥0∞) ^ e

namespace ActionFamily

/-- `Act` on points, returning the canonical typed point when it succeeds. `pp` is a separate
machine input, and `actSpec` certifies the designated description. -/
noncomputable def runAct (F : ActionFamily) {b : ℕ} (hb : 0 < b) (pp : List Bool)
    (g : (F.description b hb).Group) (x : (F.description b hb).Point) (e : ℕ) :
    ProbComp (Option (F.description b hb).Point) :=
  let D := F.description b hb
  (fun o => o.bind D.pointOfWord) <$> F.actMachine.run b pp (D.groupWord g) (D.pointWord x) e

end ActionFamily

end LevelledHE.P2

end
