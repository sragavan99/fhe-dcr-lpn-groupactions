module

public import LevelledHE.Lib.GSetup.Replay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-! # Typed deterministic replay of the coherent action generator -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G Cslib Turing.MultiTapeTM

/-- Decode one reversible gate from the tagged code of its wire indices. -/
@[no_expose] def reversibleGateDecoder : Decoder ReversibleGate.enc :=
  (Decoder.nat.sum ((Decoder.nat.pair Decoder.nat).sum
    (Decoder.nat.pair (Decoder.nat.pair Decoder.nat)))).map
    (fun
      | .inl t => .flip t
      | .inr (.inl (s, t)) => .cnot s t
      | .inr (.inr (s, u, t)) => .toffoli s u t)
    (fun
      | .flip t => .inl t
      | .cnot s t => .inr (.inl (s, t))
      | .toffoli s u t => .inr (.inr (s, u, t)))
    (fun gate => by cases gate <;> rfl)
    (fun gate => by
      rcases gate with t | (⟨s, t⟩ | ⟨s, u, t⟩) <;> rfl)

/-- Decode the declared workspace and reversible gate list. -/
@[no_expose] def reversibleCircuitDecoder : Decoder ReversibleCircuit.enc :=
  (Decoder.unary.pair reversibleGateDecoder.list).map
    (fun (n, gates) => ⟨n, gates⟩) (fun c => (c.workBits, c.gates))
    (fun _ => rfl) (fun _ => rfl)

/-- Replay the action circuit builder on any supported description and tape of the declared width. -/
theorem actionFamily_coh_typed_replay (F : ActionFamily) :
    ∃ (P : Polynomial ℕ)
      (evaluate : List Bool × List Bool × List Bool → ReversibleCircuit),
      ComputableInPolyTime evaluate (encProd encBits encCohInput) ReversibleCircuit.enc ∧
      ∀ b pp tape, F.ValidWord b pp → tape.length = F.tapeBits b →
        ∀ clock : List Bool, P.eval b ≤ clock.length →
        evaluate (clock, pp, tape) = F.coh (pp, tape) := by
  obtain ⟨P, hP⟩ := F.cohTime
  obtain ⟨raw, hraw, hstep⟩ := GSetup.detTimedOn_exists_replay hP
  let D := reversibleCircuitDecoder
  refine ⟨P, fun x => D.decode (raw (x.1, encCohInput x.2)), ?_, ?_⟩
  · have hencode : ComputableInPolyTime (fun x => encCohInput x) encCohInput encBits :=
      .of_eq fun _ => rfl
    exact D.computableInPolyTime.comp (hraw.comp
      ((ComputableInPolyTime.fst encBits encCohInput).prod
        (hencode.comp (ComputableInPolyTime.snd encBits encCohInput))))
  · intro b pp tape hpp ht clock hclock
    dsimp only
    rw [hstep b (pp, tape) ⟨hpp, ht⟩ clock hclock, D.decode_enc]

end LevelledHE.Lib.GInfraAlt

end
