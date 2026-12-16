module

public import LevelledHE.Lib.GSetup.Replay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Cslib Cslib.Probability
open Turing.MultiTapeTM

/-- Parse the four fields in the encoded Inspect result. -/
def descriptionHeaderDecoder : Decoder DescriptionHeader.enc :=
  (Decoder.nat.pair (Decoder.nat.pair (Decoder.bits.pair Decoder.nat))).map
    (fun (order, width, base, tapeBits) => ⟨order, width, base, tapeBits⟩)
    (fun desc => (desc.order, desc.pointBits, desc.baseWord, desc.tapeBits))
    (fun _ => rfl) (fun _ => rfl)

/-- A typed, total polynomial-time replay of Inspect, exact on the supported clock domain. -/
theorem actionFamily_inspect_typed_replay (F : ActionFamily) :
    ∃ (P : Polynomial ℕ) (evaluate : List Bool × List Bool → Option DescriptionHeader),
      ComputableInPolyTime evaluate (encProd encBits encBits) (encSilentOption DescriptionHeader.enc) ∧
      ∀ b pp, F.ValidWord b pp → ∀ clock : List Bool, P.eval b ≤ clock.length →
        evaluate (clock, pp) = F.inspect pp := by
  obtain ⟨P, raw, hraw, hstep⟩ := actionFamily_inspect_replay F
  let D := descriptionHeaderDecoder.option
  exact ⟨P, D.decode ∘ raw, D.computableInPolyTime.comp hraw, fun b pp hb clock hc => by
    rw [Function.comp_apply, hstep b pp hb clock hc, D.decode_enc]⟩

/-- Ports for a saved tape, the description and two Act operands, and the fallback point. -/
abbrev CappedActReplayInput := List Bool × (List Bool × List Bool × List Bool) × List Bool

/-- Encoding of the ports for one replayed capped action. -/
abbrev encCappedActReplayInput : CappedActReplayInput ↪ List Bool :=
  encProd encBits (encProd encActInput encBits)

/-- The capped Act replay sanitizes the output width just as the scheme does. This supplies
an exact deterministic prefix kernel suitable for the Boolean circuit compiler. -/
theorem actionFamily_cappedAct_replay (F : ActionFamily) :
    ∃ (P : Polynomial ℕ) (evaluate : CappedActReplayInput → List Bool),
      ComputableInPolyTime evaluate encCappedActReplayInput encBits ∧
      ∀ b pp actor point fallback, F.ValidWord b pp → actor.length = b →
        point.length = F.pointBits b → ∀ fuel, P.eval b ≤ fuel →
        (ProbComp.eval (F.act (pp, actor, point))).map
          (fun result => if result.length = point.length then result else fallback) =
        (BitString.uniformList fuel).map fun clock => evaluate (clock, (pp, actor, point), fallback) := by
  obtain ⟨P, raw, hraw, hstep⟩ := actionFamily_act_replay F
  let prepare : CappedActReplayInput → List Bool := fun x => raw (x.1, encActInput x.2.1)
  let point : CappedActReplayInput → List Bool := fun x => x.2.1.2.2
  let eval : CappedActReplayInput → List Bool := fun x =>
    if (prepare x).length = (point x).length then prepare x else x.2.2
  refine ⟨P, eval, ?_, fun b pp actor word fallback hp ha hw fuel hfuel => ?_⟩
  · have hports := ComputableInPolyTime.snd encBits (encProd encActInput encBits)
    have hseed := ComputableInPolyTime.fst encBits (encProd encActInput encBits)
    have hencoded : ComputableInPolyTime (fun x => encActInput x) encActInput encBits := .of_eq fun _ => rfl
    have hinput := hencoded.comp hports.fst'
    have hprepare : ComputableInPolyTime prepare encCappedActReplayInput encBits :=
      hraw.comp (hseed.prod hinput)
    have hpoint : ComputableInPolyTime point encCappedActReplayInput encBits := hports.fst'.snd'.snd'
    have hmatch : ComputableInPolyTime (fun x : CappedActReplayInput =>
        decide ((prepare x).length = (point x).length)) encCappedActReplayInput encBool :=
      .beq ((ComputableInPolyTime.encoding_length encBits).comp hprepare)
        ((ComputableInPolyTime.encoding_length encBits).comp hpoint)
    exact (ComputableInPolyTime.ite hmatch hprepare hports.snd').of_enc_eq (fun x => by simp [eval])
  · rw [hstep b pp actor word hp ha hw fuel hfuel, PMF.map_comp]
    rfl

end LevelledHE.Lib.GSetup
end
