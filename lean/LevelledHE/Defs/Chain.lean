module

public import LevelledHE.Defs.Levelled

/-!
# The chain of secrets (`lem:chain`)

`lem:chain`, paper-v2 p1_security.tex at f8b6d4a6. `chainView` draws each
secret at its own place: the boundary modulus `ι`, the inner modulus
`(ι, h)`, or the mask for `r` in transition key `(ι, h)`. Separate draws
remain separate when they give the same value.

`lem:chain` lists the Paillier ciphertexts and masked exponents of the view `(pk, evk, Enc(pk, b))`
in *chain order* — the challenge; then for `ι = 0, …, L-1` the `4t` encryptions under `N_{ι,0}` of
the bits of `D_{M_ι}`, followed for `h = 0, …, Γ-1` by the masked exponents `𝐲_r` (`r ∈ ℛ`) of the
transition key from `N_{ι,h}` to `N_{ι,h+1}` and then by its `J` encryptions `Enc_{N_{ι,h+1}}(z_I)`
— and says which secret each group uses: the factors of a modulus *hide* the ciphertexts under it
(and are otherwise used only through the modulus they form, and to form the next group as the
plaintexts of its ciphertexts or as the vector `𝐱` of its masked exponents); a mask `𝐟_r` hides
`𝐲_r` and forms the plaintexts `z_I(𝐟)` of the next group; the factors of `M_L` are used only by the
values they hide.

**The Lean form.** `chainView` samples the view **in chain order**, group by group, with fresh
draws, and so *displays* the chain: which modulus each group is encrypted under, which secret
forms its plaintexts (or its vector `𝐱`), and fresh randomness for every value:
- the challenge: `drawCleanBit t M_0 b`, encrypted under `M_0`, with its plaintext from the bit `b`;
- the key bits of layer `ι`: `drawKeyBits t N_{ι,0} x`, encrypted under `N_{ι,0}`, with the
  plaintexts the bits `x` of `D_{M_ι}`;
- the masked exponents of the key `(ι, h)`: `drawMasked P x`, which draws the matrices `𝐀_r` and the
  masks `𝐟_r` capped at `w_r` (the secrets that hide `𝐲_r`) and returns `𝐲_r = 𝐀_r 𝐟_r + 𝐱`, where
  `x` are the bits of `D^{(Q)}_{N_{ι,h}}`;
- the monomial encryptions of the key `(ι, h)`: `drawMonomials π N_{ι,h+1} 𝐟`, encrypted under
  `N_{ι,h+1}`, with the plaintexts `z_I(𝐟)` in the order of the dictionary.
The moduli (with their factors) are sampled first, exactly as KeyGen samples them. When `L > 0`,
the last monomial encryptions are under `M_L`. `lem:chain` states that the view of the scheme
has the law of `chainView`, with the scheme's capped samplers and with the exact ones of
`lem:samplers`(f): an **identity of laws, a reordering** of the draws. Dummy keys and the clear
branch give the same fixed views in both.

Under L13′, `lem:chain` is an identity of laws. The paper's structural
uses-only property is carried by the polynomial-time simulators in the
proof of `thm:levelled-secure`. Those simulators reconstruct the view at
each hybrid step with the replaced secret unavailable.
-/

@[expose] public section

namespace LevelledHE

open Cslib

namespace LevelledSetup

variable (S : LevelledSetup)

open Classical in
/-- **The view `(pk, evk, Enc(pk, b))` sampled in chain order** (`lem:chain`): the moduli as in
KeyGen (a dummy key if a prime sampler is exhausted); then the challenge under `M_0`; then, for each
layer `ι < L`, the encryptions under `N_{ι,0}` of the bits of `D_{M_ι}`, and for each `h < Γ` the
masked exponents of the transition key leaving `N_{ι,h}` (with `𝐱` the bits of `D^{(Q)}_{N_{ι,h}}`)
followed by its monomial encryptions under `N_{ι,h+1}` (with the plaintexts `z_I(𝐟)` of its masks).
Every value is drawn fresh. This displays which modulus each group is under and which secret
forms its plaintexts. -/
noncomputable def chainView (lam L : ℕ) (b : Bool) : DrawComp View :=
  if S.Tests lam then do
    let P := S.prm lam
    let π := S.tp lam
    let t := P.t
    let Γ := P.Gamma
    let bnd ← (List.range (L + 1)).mapM fun _ => drawModulus t (logLam lam)
    let inn ← (List.range L).mapM fun _ => (List.range Γ).mapM fun _ => drawModulus t (logLam lam)
    match bnd.mapM id, inn.mapM (·.mapM id) with
    | some bnd, some inn =>
      let M : ℕ → ℕ := fun ι => modOf (bnd.getD ι (0, 0))
      let Nm : ℕ → ℕ → ℕ := fun ι h => if h < Γ then modOf ((inn.getD ι []).getD h (0, 0))
        else M (ι + 1)
      -- the challenge, hidden by the factors of `M_0`; plaintext from `b`
      let challenge ← drawCleanBit t (M 0) b
      let layers ← (List.range L).mapM fun ι => do
        -- hidden by the factors of `N_{ι,0}`; plaintexts from the factors of `M_ι`
        let keyBits ← drawKeyBits t (Nm ι 0) fun i => (decExpOne (M ι)).testBit i
        let keys ← (List.range Γ).mapM fun h => do
          -- hidden by the masks; `𝐱` from the factors of `N_{ι,h}`
          let m ← drawMasked P fun i => (decExp (Nm ι h) π.Q).testBit i
          -- hidden by the factors of `N_{ι,h+1}`; plaintexts from the masks
          let mons ← drawMonomials π (Nm ι (h + 1)) m.2.1
          pure (⟨Nm ι h, Nm ι (h + 1), m.1, m.2.2, mons⟩ : TransitionData)
        pure (keyBits, keys)
      pure
        { pk := .modulus (M 0)
          evk := .key
            { boundary := (List.range (L + 1)).map M
              inner := (List.range L).map fun ι => (List.range Γ).map (Nm ι)
              keyBits := layers.map Prod.fst
              transitions := layers.map Prod.snd }
          challenge := writeBits (4 * t) challenge }
    | _, _ => pure ⟨.modulus 0, .zero, List.replicate (4 * t) false⟩
  else pure ⟨.empty, .empty, [b]⟩

end LevelledSetup

end LevelledHE

end
