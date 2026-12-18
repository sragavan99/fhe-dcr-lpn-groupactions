# Lean formalisation of the paper, version 3 with its short-exponent update

## 1. What this is

This folder holds the Lean 4 formalisation of the paper

> **Fully Homomorphic Encryption from Circular Variants of DCR and LPN, or of Group-Action Diffie–Hellman** (version 3, with the update of Section 1.3).

It is a snapshot of the development repository, taken on 17 December 2026.

- **Its Lean files are those of the latest freeze, apart from comments.** `LevelledHE.lean`, the Lake files, `STATUS.md`, `proved.txt` and the three scripts in `scripts/` are byte-identical to the development repository at the freeze. So is the `LevelledHE/` tree, except that the comments of 70 short-exponent files were edited for publication: they name the paper's Assumptions 1.1 and 1.2 and Theorems 5 and 6, or an item's label, where the development copy cites an unpublished text. Every edit stays within its line, and no code changed. `FROZEN.sha256` lists the hashes of the frozen files as shipped here (section 8).
- **Only documentation changed after the freeze.** Besides those comments, `CORRESPONDENCE.md` was updated, in documentation only: its short-exponent section records the proofs that discharged the obligations it listed, and names its items as the comments do.
- **The files of Part I and Part II are unchanged since the release of 16 December 2026.** That release is this repository's previous version of this folder. The update adds the short-exponent part, its replay record and updated status files, and it removes the maintenance helper `scripts/manifest.py` (section 8).

The folder holds three things:

- the Lake package (library `LevelledHE`);
- three of the package's scripts in `scripts/`: the status audit (`audit.py` with `Audit.lean`) and one helper;
- the result files of the kernel replays in `replay/` (section 2).

This README replaces the package's internal development README. Development records (run reports, audit reports, work briefs, drafting tools and the three maintenance scripts of section 8) are not included.

All paths below are relative to this folder.

The package covers three parts:

| Part | Where in the paper (version 3) | Lean labels | Status |
|---|---|---|---|
| **Part I**: levelled HE and FHE from DCR and LPN (classical) | Sections 5–11, Appendices A–E; Theorems 1 and 2 | 66 | **all 66 proved** |
| **Part II**: levelled HE and FHE from group-action Diffie–Hellman, with a quantum evaluator | Sections 12–17 and Appendix H; Theorems 3 and 4 (Appendices F and G are not formalised, section 9) | 29 (names contain `_g_`) | **all 29 proved** |
| **Short-exponent part**: levelled HE from short-exponent DDH over the units modulo N², and FHE under a key cycle (classical) | Section 1.3; Assumptions 1.1 and 1.2, Theorems 5 and 6 | 49 (names contain `_se_`) | **all 49 proved** |

The paper numbers four short-exponent labels: Assumption 1.1 (`asm:se-ddh`), Assumption 1.2 (`asm:se-cycle`), Theorem 5 (`thm:se-levelled`) and Theorem 6 (`thm:se-fhe`), all in Section 1.3, "Update: Homomorphic Encryption from Short-Exponent DDH". The remaining short-exponent declarations formalise the proofs of Theorems 5 and 6. Their natural-language proofs are in preparation for a later revision of the paper. They are named by their labels (`se-…`), which the paper does not yet number.

The development project also held the second version's Part II (26 statements, never proved). It was removed before the release of 16 December. Version 3 still uses 24 files of `LevelledHE/Defs/P2/` and 9 of `LevelledHE/Sanity/P2/`: the quantum model it shares with the second version (section 7).

## 2. Status

**Every label is proved (144 of 144), and Lean's kernel checker has replayed the whole library.** That is 66 of 66 in Part I, 29 of 29 in Part II and 49 of 49 in the short-exponent part.

- `STATUS.md` says "144 of 144 labels proved", and `proved.txt` lists the same 144 labels. There are no open labels.
- `scripts/audit.py` generated `STATUS.md`. It runs `scripts/Audit.lean` on the built library (section 3). Under that audit, a label is **proved** when three conditions hold:
  - the theorem `LevelledHE.<label>` exists;
  - its type is exactly `LevelledHE.Statements.<label>`;
  - it depends on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. In particular it does not depend on `sorryAx`, so no `sorry` lies anywhere beneath it.
- The audit fails in any of these cases:
  - a label is missing or has the wrong type;
  - any constant of the project depends on another axiom or declares one;
  - any constant outside the modules `LevelledHE.Proofs.*` contains `sorry`;
  - a label listed in `proved.txt` is not proved.
- **There is no `sorry` in the project.** A text search of every Lean file of the library (`LevelledHE/` and `LevelledHE.lean`) finds neither `sorry` nor `sorryAx`. Elsewhere the word occurs only in `scripts/`, in the header of `proved.txt` and in this README. This repository's continuous integration checks this, builds with every warning treated as an error, runs the audit and replays the kernel check (`.github/workflows/ci.yml`).
- **Kernel replay.** Lean's `leanchecker` (toolchain `leanprover/lean4:v4.37.0-rc2`) replayed all 1382 modules of `LevelledHE`.
  - It ran one module per process, 6 at a time, in the development repository. The folder `replay/7c3bb733/` is named after the development commit at which it ran.
  - That commit's `LevelledHE/` tree (`2237559bf7e9a90f2dc1c4429aa42b05b70ab6c3`) differs from this folder's only in the comments of section 1. This repository's continuous integration replays this folder's exact tree on every push to `main` and on every pull request.
  - All 1382 modules replayed in the first pass, and none had to be retried. The summary ends "REPLAY OK: all 1382 modules replayed by the kernel".
  - Wall time was 14 minutes. The peak memory of a single module was 5.5 GB (5451 MB, `LevelledHE.Lib.GReadAlt.ClosedReplayPayload`).
  - Mathlib and cslib-frontier were not replayed: their compiled files are taken as built. `leanchecker` without `--fresh` replays a module's own declarations on top of its imports.
  - The results are in `replay/7c3bb733/`:
    - `summary.txt`, the summary;
    - `pass1.tsv`, one line per module with module, exit status, seconds and peak memory in MB;
    - `pass2.tsv`, the retry pass, which is empty.
  - `replay/83447a6c/` is the replay of the release of 16 December. It covered that release's 1041 modules, which are all still here unchanged, with the same result.
- **Frozen.**
  - Each part's statement layer was frozen before its proofs landed. `FROZEN.sha256` records the hashes of the frozen files (section 8).
  - The short-exponent part's statements were frozen on 17 December 2026. One of them was amended afterwards, by a change of parentheses (see below).
- **The statements were audited before their freezes.**
  - **Part I.** The 54 original statements had an internal pre-pass and an external audit. The 12 statements added at the paper's re-freeze had an internal pre-pass and, at the release of 16 December, an external audit. No round found a blocking or major issue. One minor finding concerns the strength of a sanity check, not a statement, and was recorded without change.
  - **Part II.** Reviewers who had not drafted the statement layer audited it against the frozen text of version 3. An earlier round raised one blocking finding, which was fixed. The final round found no blocking issue and asked for no change.
  - **The short-exponent part.** An internal pre-pass by six reviewers, then an external audit by four, compared all short-exponent definitions, assumptions, statements and sanity checks with their natural-language statements. Neither round found a blocking or major issue. The external round's single minor finding concerned the index of those statements, not the Lean. The internal round's minor findings were fixed before the freeze.
  - **One short-exponent statement was found false while proving, and amended.** The first conjunct of `thm_se_security_quant` was written without parentheses around an `↔`. Since `↔` binds more loosely than `→` in Lean, it read `(0 < ε → ε < 1 → …) ↔ 2/3 < ε`, which is false at ε = 0. The proof run proved its negation instead. The amendment adds the parentheses, `0 < ε → ε < 1 → ((…) ↔ 2/3 < ε)`, and changes nothing else; its docstring records this. An independent reviewer checked the amended clause before it was proved. A parenthesised print of all 49 short-exponent statements found no other place where precedence decides the meaning.
  - All files under `LevelledHE/Defs/`, `LevelledHE/Sanity/` and `LevelledHE/Statements/` are byte-identical to the files their audits covered, apart from that amendment and the comment edits of section 1.

### How statements and proofs appear in Lean

- A paper label such as `lem:g-phase` corresponds to the statement file `LevelledHE/Statements/lem_g_phase.lean`. That file defines `LevelledHE.Statements.lem_g_phase` as a `def … : Prop`. Its docstring cites the source text and states any declared deviation.
- The proof is in `LevelledHE/Proofs/lem_g_phase.lean`, as `theorem lem_g_phase : Statements.lem_g_phase` inside `namespace LevelledHE`, so its full name is `LevelledHE.lem_g_phase`. All 144 labels follow this pattern.
- To check what is claimed, read the `def` in `Statements/`. To check that it is proved, look at the theorem of the same name in `Proofs/` or run the audit (section 3).

## 3. How to build

Building was **not** re-run for this snapshot outside the development repository. The configuration and commands below come from the package's own files. This repository's continuous integration builds, audits and replays the folder on every push to `main` and on every pull request (`.github/workflows/ci.yml`).

- Toolchain: `leanprover/lean4:v4.37.0-rc2` (`lean-toolchain`).
- Dependency: cslib-frontier at commit `cb77c89a31b2e9be9821f394aa5cc5d861b1dc4d` (`lakefile.toml`). Through it, the package uses cslib `25276c4f` and Mathlib `0c200c9b`. `lake-manifest.json` pins every revision.
- All Lean files use Lean's module system (`module` headers, `public import`, exposed public sections), as cslib-frontier does.

```bash
cd lean
lake env true                                                  # fetches the dependencies at the revisions in lake-manifest.json
(cd .lake/packages/cslib-frontier && scripts/cache/ensure.sh)  # the dependency's own script: restores prebuilt build caches
lake build
```

- The build caches take about 12 GB. The cache step is optional. Without it, Mathlib and cslib-frontier are compiled from source.
- Do not run `lake update`. It may change `lake-manifest.json`, which is frozen.
- The root module `LevelledHE.lean` imports all 1382 library files, so `lake build` checks everything.
- Expect no `declaration uses 'sorry'` warning, since the project contains no `sorry`.

### Checking the status yourself

The audit needs neither git nor the development repository.

```bash
cd lean
python3 scripts/audit.py --status STATUS.check.md      # after `lake build`; runs `lake env lean scripts/Audit.lean`
diff STATUS.md STATUS.check.md
```

- **`audit.py`** prints one `FAIL` line per problem, then a summary. The expected summary is `audit: 144 labels, 144 proved, 0 problems`, with exit status 0.
  - Without `--status`, it overwrites `STATUS.md`. The command above writes to a separate file so that the shipped one can be compared; the `diff` should print nothing.
  - `scripts/Audit.lean` is the Lean side of the audit. It is not part of the library.
- **Other scripts.** `scripts/stubs.py` (which wrote the proof stubs and `LevelledHE.lean`) is a development helper that readers do not need. The development helpers that wrote and checked `FROZEN.sha256` are not shipped (section 8).

### Replaying the kernel check yourself

After `lake build`, the following command replays each of the 1382 modules of `LevelledHE` with Lean's `leanchecker`, one module per process, 6 at a time. It needs no git.

```bash
cd lean
find LevelledHE -name '*.lean' | sed -e 's|\.lean$||' -e 's|/|.|g' | sort | xargs -P 6 -I{} sh -c 'lake env leanchecker {} > /dev/null 2>&1 || echo "FAILED {}"'
```

- **Expected output: nothing at all.** Each module that does not replay prints one `FAILED <module>` line. A module killed for lack of memory also shows up this way, so rerun such a module on its own.
- **Memory.** Each process needs up to about 5.5 GB; the largest module peaked at 5.5 GB in the recorded replay. Six at a time therefore needs about 33 GB. Lower `-P` on a smaller machine.
- **What it covers.** Like the recorded replay, it checks the library's own declarations on top of the built Mathlib and cslib-frontier.
- **Safety.** Module names contain only letters, digits, `_` and `.`, so substituting them into the `sh -c` command is safe.

## 4. Main theorems

The paper's headline results are Theorems 1–6. The Lean statements are existential or universal propositions over the definitions of section 6. All six are proved.

| Paper (version 3) | Lean statement | Statement file | Status | In plain words |
|---|---|---|---|---|
| **Theorem 1** (`thm:p1-levelled`) | `LevelledHE.Statements.thm_p1_levelled` | `LevelledHE/Statements/thm_p1_levelled.lean` | **proved**: `LevelledHE.thm_p1_levelled` in `LevelledHE/Proofs/thm_p1_levelled.lean` | If DCR (exponent εD) and LPN (exponent εL, noise rate n^−δ) hold with min(εD, εL) > (1−δ)/2, then for each admissible rational θ there is a strict levelled HE scheme for Boolean circuits. It is IND-CPA secure with the evaluation key public, correct at every input arity, and its ciphertexts have at most B·log^(θ+2) λ bits. |
| **Theorem 2** (`thm:p1-fhe`) | `LevelledHE.Statements.thm_p1_fhe` | `LevelledHE/Statements/thm_p1_fhe.lean` | **proved**: `LevelledHE.thm_p1_fhe` in `LevelledHE/Proofs/thm_p1_fhe.lean` | If Part I's key-cycle assumption holds at a template (α, θ, δ′), there is a compact FHE scheme. It is multi-hop correct, IND-CPA secure with the evaluation key public, and its ciphertexts have at most B·log^(θ+2) λ bits. |
| **Theorem 3** (`thm:g-levelled`) | `LevelledHE.Statements.thm_g_levelled` | `LevelledHE/Statements/thm_g_levelled.lean` | **proved**: `LevelledHE.thm_g_levelled` in `LevelledHE/Proofs/thm_g_levelled.lean` | Fix any effective group action of prime order `F`. The explicit scheme `levelledScheme F` has a strict secret-key length and a uniformly negligible correctness error. If `F` also satisfies DDH at some exponent εA > 0, the scheme is a levelled HE scheme with a quantum evaluator (`IsQuantumLevelledHE`). Its ciphertexts then have (log λ)^O(√(log log λ)) bits, and it is IND-CPA secure against quantum adversaries with quantum advice. |
| **Theorem 4** (`thm:g-fhe`) | `LevelledHE.Statements.thm_g_fhe` | `LevelledHE/Statements/thm_g_fhe.lean` | **proved**: `LevelledHE.thm_g_fhe` in `LevelledHE/Proofs/thm_g_fhe.lean` | Fix any effective group action of prime order `F` that satisfies Part II's key-cycle assumption. The explicit scheme `closedScheme F` is an FHE scheme with a quantum evaluator (`IsQuantumFHE`). It is multi-hop correct (`QuantumMultiHopCorrect`), and its ciphertexts have at most B·(log λ)^(K·√(log log λ)) bits, hence λ^o(1) bits. |
| **Theorem 5** (`thm:se-levelled`) | `LevelledHE.Statements.thm_se_levelled` | `LevelledHE/Statements/thm_se_levelled.lean` | **proved**: `LevelledHE.thm_se_levelled` in `LevelledHE/Proofs/thm_se_levelled.lean` | Fix any prime sampler `P` whose set of bit lengths contains all large fourth powers. If short-exponent DDH holds for `P` at an exponent ε with 2/3 < ε < 1, the explicit scheme `levelledScheme P` satisfies the stated correctness bounds (including the sampler's failure and collision terms), has ciphertexts of at most 2^23·log⁶ λ bits and polynomial running times, and satisfies the stated security bounds. If in addition `P`'s error bounds are negligible, as for the uniform prime sampler, it is a strict levelled HE scheme (`IsLevelledHE`) that is correct at every input arity (`AnyArityCorrect`). |
| **Theorem 6** (`thm:se-fhe`) | `LevelledHE.Statements.thm_se_fhe` | `LevelledHE/Statements/thm_se_fhe.lean` | **proved**: `LevelledHE.thm_se_fhe` in `LevelledHE/Proofs/thm_se_fhe.lean` | For the same prime samplers, the explicit closed scheme `SE.closedScheme P` has the stated correctness and multi-hop error bounds and ciphertexts of at most 2^23·log⁶ λ bits. If `P`'s error bounds are negligible (true for the uniform prime sampler) and the short-exponent key-cycle assumption holds for `P`, it is a compact FHE scheme (`IsFHE`) that is multi-hop correct (`MultiHopCorrect`). |

Notes.

- **Pinned schemes.** Theorems 3–6 are stated about explicit constructions: `LevelledHE.G.levelledScheme`, `LevelledHE.G.closedScheme`, `LevelledHE.SE.levelledScheme` and `LevelledHE.SE.closedScheme`. Theorems 1 and 2 are existential. Their proofs build the witnesses as wrappers of the Part I constructions: `LevelledHE.Lib.Main.wrappedScheme` in `LevelledHE/Lib/Main/Wrapper.lean`, and the closed scheme `LevelledHE.Lib.FHE.closedScheme` in `LevelledHE/Lib/FHE/ClosedWrapper.lean`.
- **The prime sampler of Theorems 5 and 6.** The Lean statements are the general ones: they hold for every prime sampler with fourth-power coverage, with bounds in the sampler's failure and single-prime bounds δ and ε. The paper's statements for uniform primes follow through the uniform instance. `lem_se_uniform_sampler` gives a sampler `P` with `P.IsUniform`, coverage of every fourth power from 64 on, and negligible error bounds. Its modulus law is Part I's.
- **The exponent range.** The Lean statement of Theorem 5 accepts every ε with 2/3 < ε < 1. The paper discusses which of these exponents known attacks leave open.
- **Efficiency is stated at procedure level** in Theorems 3 and 4. The efficiency of the quantum evaluator is declared *partial*: the statements bound the evaluator's procedure (classical builder, controller, qubits and operations), and compiling it into a fixed gate set with a size bound is not formalised. See "Partial (L25)" in `CORRESPONDENCE.md`. The audit judged Theorems 3 and 4, and the efficiency lemmas `lem_g_efficiency` and `lem_g_closed_efficiency`, weaker than the paper only in this declared efficiency content and, for the levelled scheme, in how key generation's cost grows with the depth (reading 2 of L60).
- **Which source text is cited.**
  - The Lean docstrings cite the frozen source text of each part.
    - For Part II they cite `paper-v3 <file>.tex at 42f397fa`.
    - For Part I they cite `paper-v2 … at f8b6d4a6` or `at f625dadd`. These are the second version's source files, from which version 3 typesets Part I, so Part I's labels are the same in both versions.
    - The short-exponent docstrings name each item by its label, and cite the paper where it numbers the item: in Section 1.3, `asm:se-ddh` is Assumption 1.1, `asm:se-cycle` is Assumption 1.2, `thm:se-levelled` is Theorem 5 and `thm:se-fhe` is Theorem 6. The natural-language statements and proofs of the other items are in preparation; a docstring that mentions "the written statement" or "the written proof" refers to them.
  - The theorem, assumption and definition numbers in this README come from the paper's version 3 source with its Section 1.3 update.
  - Theorems 2 and 4 read word for word as in the cited text. Theorems 1 and 3 differ from it only in the sentence that names their assumptions.
- **All labels.** `STATUS.md` lists every label with its Lean name and status. A label's statement file always has the label's name (section 2).

## 5. Assumptions

Each hardness assumption that a headline theorem takes as a hypothesis is listed below.

| Paper (version 3) | Lean name | File | Used by |
|---|---|---|---|
| Assumption 4.6 (`asm:dcr`), DCR with exponent εD | `LevelledHE.DCRAssumption` | `LevelledHE/Defs/Assumptions.lean` | Theorem 1 (`thm_p1_levelled`) |
| Assumption 4.7 (`asm:lpn`), dense low-noise LPN over small prime fields | `LevelledHE.LPNAssumption` | `LevelledHE/Defs/Assumptions.lean` | Theorem 1 (`thm_p1_levelled`) |
| Assumption 10.9 (`asm:cycle`), key cycle of Part I | `LevelledHE.KeyCycleAssumption` | `LevelledHE/Defs/Cycle.lean` | Theorem 2 (`thm_p1_fhe`) |
| Assumption 4.12 (`asm:g-ddh`), decisional group-action Diffie–Hellman | `LevelledHE.G.DDHAssumption` | `LevelledHE/Defs/G/DDH.lean` | Theorem 3 (`thm_g_levelled`) |
| Assumption 16.8 (`asm:g-cycle`), key cycle of one action secret | `LevelledHE.G.KeyCycleAssumption` | `LevelledHE/Defs/G/ClosedCycle.lean` | Theorem 4 (`thm_g_fhe`) |
| Assumption 1.1 (`asm:se-ddh`), short-exponent DDH over the units modulo N² | `LevelledHE.SE.SEDDHAssumption` | `LevelledHE/Defs/SE/Assumptions.lean` | Theorem 5 (`thm_se_levelled`) |
| Assumption 1.2 (`asm:se-cycle`), short-exponent key cycle | `LevelledHE.SE.KeyCycleAssumption` | `LevelledHE/Defs/SE/Cycle.lean` | Theorem 6 (`thm_se_fhe`) |

Notes.

- **Namespaces matter.** The three `KeyCycleAssumption`s, `LevelledHE.KeyCycleAssumption`, `LevelledHE.G.KeyCycleAssumption` and `LevelledHE.SE.KeyCycleAssumption`, are different definitions.
- **Short-exponent DDH in Lean.**
  - The secret exponent is short: `seddhSetup` draws it uniformly from [0, 2^ℓ), while the modulus N has about 2t bits with t = `seT ℓ` ≈ ℓ^(8/3).
  - The challenge exponents are long, drawn from [0, N²), and the random side carries an extra factor (1+N)^a.
  - Adversaries of size 2^(ℓ^ε) must have advantage at most 2^(−ℓ^ε) from a cutoff on. The assumption also asserts that t(ℓ) lies in the sampler's set of lengths from that cutoff on.
  - The game laws are `seddhReal` and `seddhRandom` in the same file.
  - The Lean form fixes each advised machine before its cutoff (D1). Like Part I's DCR and LPN, it is therefore a variant of the paper's circuit form: the paper's Assumption 1.1 at any larger exponent implies it, through the simulation of D1, which is not proved in Lean. Theorem 5 follows from the paper's assumption by applying the Lean theorem at an exponent strictly between 2/3 and the paper's.
- **Other hypotheses of the theorems.**
  - Theorems 1 and 2 also take the paper's numeric conditions on the exponents.
  - Theorem 2 also requires that (α, θ, δ′) be a template. This is `LevelledHE.IsTemplate` in `LevelledHE/Defs/Template.lean`, Definition 8.1 in the paper.
  - In Theorem 3, the DDH hypothesis appears inside the statement, as `∀ εA : ℝ, DDHAssumption F εA → IsQuantumLevelledHE E width`. The clauses before it carry no assumption. They give the key-generation equation, the strict key length, the bound on `width` and uniform correctness. Compactness with respect to `width` is part of `IsQuantumLevelledHE`.
  - Theorems 5 and 6 take a prime sampler with fourth-power coverage. Their strict conclusions also take negligible sampler errors; Theorem 5 accepts the uniform sampler in place of that hypothesis.
- **The group action and the prime sampler are not assumptions.**
  - The group action is the structure `LevelledHE.G.ActionFamily` in `LevelledHE/Defs/G/Family.lean`, Definition 4.11 in the paper. Its fields carry that definition's requirements: polynomial-time Setup, Act and Coh, and the failure bounds. Theorems 3 and 4 quantify over every `F : ActionFamily`.
  - The prime sampler is the structure `LevelledHE.SE.PrimeSampler` in `LevelledHE/Defs/SE/PrimeSampler.lean`. It has one procedure and one clock for all bit lengths, a set of bit lengths on which its failure bound δ and single-prime bound ε hold, and 2δ + ε < 1 there. The uniform instance is identified by `PrimeSampler.IsUniform` in the same file. A safe-prime instance, which needs a density hypothesis on safe primes, is in `LevelledHE/Defs/SE/SamplerInstances.lean`.
- **Adversary models.**
  - Part I's and the short-exponent part's assumptions are stated against advised classical machines, `LevelledHE.AdvisedTest` in `LevelledHE/Defs/Adversary.lean`, in place of circuits (deviation D1 in `CORRESPONDENCE.md`).
  - Part II's assumptions are stated against quantum circuits with quantum advice, `LevelledHE.P2.QuantumTest` in `LevelledHE/Defs/P2/Quantum.lean` (convention D7).
- **Where the group-action DDH game is defined.** The tuple laws of Part II's DDH game come from the shared quantum model's file `LevelledHE/Defs/P2/Assumptions.lean` (section 7), as `LevelledHE.P2.encodeGADH`, `LevelledHE.P2.gadhReal` and `LevelledHE.P2.gadhRandom`.
- **A variant not used by the headlines.** `LevelledHE.G.PointwiseDDH`, in the same file as `DDHAssumption`, is a pointwise variant. Only `rem_g_published_pp` (Proposition 12.1) uses it.

## 6. Key definitions

### Version 3, Part II (namespace `LevelledHE.G` unless stated)

| Paper (version 3) | Lean name | File |
|---|---|---|
| Definition 4.4 (`def:qlhe`), levelled HE with a quantum evaluator | `LevelledHE.G.IsQuantumLevelledHE`, on `LevelledHE.G.QuantumLevelledScheme` | `LevelledHE/Defs/G/SchemeEfficiency.lean`, `LevelledHE/Defs/G/Scheme.lean` |
| Definition 4.5 (`def:qfhe`), FHE with a quantum evaluator | `LevelledHE.G.IsQuantumFHE`, `LevelledHE.G.QuantumMultiHopCorrect`, on `LevelledHE.G.QuantumFHEScheme` | `LevelledHE/Defs/G/SchemeEfficiency.lean`, `LevelledHE/Defs/G/MultiHop.lean`, `LevelledHE/Defs/G/Scheme.lean` |
| Scheme syntax, compactness, strictness, IND-CPA | `LevelledHE.G.QuantumScheme` and its `Compact`, `Strict`, `INDCPA` | `LevelledHE/Defs/G/Scheme.lean` |
| Definition 4.11 (`def:g-action`), effective group action of prime order | `LevelledHE.G.ActionFamily`, `LevelledHE.G.GroupAction` | `LevelledHE/Defs/G/Family.lean`, `LevelledHE/Defs/G/Action.lean` |
| Definition 12.3 (`def:g-params`), parameters of Part II | `LevelledHE.G.params` | `LevelledHE/Defs/G/Params.lean` |
| Construction 15.1 (`cons:g-levelled`), the levelled scheme | `LevelledHE.G.levelledScheme` | `LevelledHE/Defs/G/LevelledEval.lean` |
| Construction 16.2 (`cons:g-closed`), the closed scheme | `LevelledHE.G.closedScheme` | `LevelledHE/Defs/G/ClosedEval.lean` |
| Evaluator schedule installed in both schemes | `LevelledHE.G.EvalSchedule.ofCoh` | `LevelledHE/Defs/G/Scheme.lean` |
| Ciphertext-width bound of Theorem 3 | `LevelledHE.G.LevelledWidthBound` | `LevelledHE/Defs/G/LevelledEfficiency.lean` |
| Quantum circuits and quantum adversaries (Section 4) | `LevelledHE.P2.QuantumCircuit`, `LevelledHE.P2.QuantumTest` | `LevelledHE/Defs/P2/Quantum.lean` |

### Part I (namespace `LevelledHE`)

| Paper (version 3) | Lean name | File |
|---|---|---|
| Definition 4.1 (`def:lhe`), levelled HE | `LevelledHE.LevelledScheme`, `LevelledHE.LevelledScheme.IsLevelledHE`, `LevelledHE.LevelledScheme.AnyArityCorrect` | `LevelledHE/Defs/HE.lean` |
| Definition 4.2 (`def:fhe`), FHE | `LevelledHE.IsFHE` | `LevelledHE/Defs/FHE.lean` |
| Definition 4.3 (`def:multihop`), multi-hop correctness | `LevelledHE.MultiHopCorrect` | `LevelledHE/Defs/FHE.lean` |
| IND-CPA with the evaluation key public | `Encryption.NonuniformINDCPAOn`, from cslib-frontier, used inside `IsLevelledHE` and `IsFHE` and stated again in `thm_p1_fhe` | (dependency) |
| Definition 8.1 (`def:params`), templates and parameters | `LevelledHE.IsTemplate`, `LevelledHE.params` | `LevelledHE/Defs/Template.lean`, `LevelledHE/Defs/Params.lean` |
| Construction 8.8 (`cons:levelled`), the levelled scheme | `LevelledHE.LevelledSetup` with `keyGen`, `enc`, `eval`, `dec` | `LevelledHE/Defs/Levelled.lean` |
| Construction 10.2 (`cons:closed`), the closed scheme | `LevelledHE.LevelledSetup` with `closedKeyGen`, `closedEnc`, `closedEval`, `closedDec` | `LevelledHE/Defs/Closed.lean` |

### Short-exponent part (namespace `LevelledHE.SE`)

The short-exponent part uses Part I's definitions of levelled HE, FHE, multi-hop correctness and IND-CPA (the table above) unchanged. Its own definitions:

| Source label | Lean name | File |
|---|---|---|
| `def:se-prime-sampler`, prime sampler | `LevelledHE.SE.PrimeSampler`, with `modulusLaw`, `CoversFourthPowersFrom`, `IsUniform` | `LevelledHE/Defs/SE/PrimeSampler.lean` |
| `asm:se-ddh` (Assumption 1.1), short-exponent DDH | `LevelledHE.SE.SEDDHAssumption`, `SEDDHBoundFrom`, `seddhReal`, `seddhRandom` | `LevelledHE/Defs/SE/Assumptions.lean` |
| `def:se-params`, parameters | `LevelledHE.SE.params` | `LevelledHE/Defs/SE/Params.lean` |
| `cons:se-levelled`, the levelled scheme (Theorem 5) | `LevelledHE.SE.levelledScheme` | `LevelledHE/Defs/SE/LevelledScheme.lean` |
| `cons:se-closed`, the closed scheme (Theorem 6) | `LevelledHE.SE.closedScheme` | `LevelledHE/Defs/SE/Closed.lean` |
| `asm:se-cycle` (Assumption 1.2), the short-exponent key cycle | `LevelledHE.SE.KeyCycleAssumption`, `keyCycleGame` | `LevelledHE/Defs/SE/Cycle.lean` |

## 7. Map of the package

```
README.md             this file
lakefile.toml         Lake configuration (frozen)
lean-toolchain        Lean version (frozen)
lake-manifest.json    pinned dependency revisions (frozen)
.gitignore            from the package
LevelledHE.lean       root module; imports all 1382 library files
CORRESPONDENCE.md     paper ↔ Lean correspondence: deviations, declared readings, per-label notes
STATUS.md             status of all 144 labels (written by scripts/audit.py)
proved.txt            the 144 proved labels
FROZEN.sha256         SHA-256 hashes of the frozen files (section 8)
scripts/              status audit and a helper script (3 of the 6 frozen script files; section 3)
replay/7c3bb733/      kernel replay of this folder's library: summary.txt, pass1.tsv (one line per module), pass2.tsv (empty); section 2
replay/83447a6c/      kernel replay of the release of 16 December (1041 modules)
LevelledHE/
  Defs/        definitions and assumptions (115 files, frozen)
  Statements/  one file per label, a `def … : Prop` (144 files, frozen)
  Proofs/      one file per label, the proof (144 files)
  Sanity/      machine-checked sanity checks of the definitions and statements (71 files, frozen)
  Lib/         helper lemmas of the proofs (908 files: 402 for Part I, 301 for Part II, 205 for the short-exponent part)
```

`LevelledHE.lean` imports every one of the 1382 Lean files under `LevelledHE/`. No file imports a project module that is missing.

### Part I: shared by both versions of the paper

- `LevelledHE/Defs/*.lean` and `LevelledHE/Defs/Amend/` (29 files together).
- The 66 statement files and 66 proof files of the labels without `_g_` or `_se_` in their names.
- `LevelledHE/Sanity/*.lean` and `LevelledHE/Sanity/Amend/` (33 files together).
- 402 files in the 56 directories of `LevelledHE/Lib/` whose names start with neither `G` nor `SE`.
- Together these are 596 files. They import nothing else from the project: no Part I file imports a Part II or short-exponent file.

### Part II

- `LevelledHE/Defs/G/`: 36 files, namespace `LevelledHE.G`.
- The 29 statement files `LevelledHE/Statements/*_g_*.lean` and the 29 proof files `LevelledHE/Proofs/*_g_*.lean`.
- `LevelledHE/Sanity/G/`: 17 files.
- The proof helpers: 301 files in 14 directories of `LevelledHE/Lib/`:
  - `GInfra/`, `GInfraAlt/`
  - `GSetup/`, `GSetupAlt/`
  - `GTransition/`
  - `GRead/`, `GReadAlt/`
  - `GLevelled/`, `GLevelledAlt/`
  - `GSecurity/`, `GSecurityAlt/`
  - `GClosed/`
  - `GCycle/`, `GCycleAlt/`

  No proof imports one of these files, `LevelledHE/Lib/GReadAlt/FormLaneCommand.lean`; only `LevelledHE.lean` imports it.
- **The shared quantum model.**
  - All 24 files of `LevelledHE/Defs/P2/` and all 9 files of `LevelledHE/Sanity/P2/`, namespace `LevelledHE.P2`.
  - They come from the second version's Part II and keep its names. Among them are the quantum circuit model (`Quantum.lean`), programs and procedures (`Program.lean`, `Procedures.lean`, `Implementations.lean`), the group-action base (`Family.lean`) and the DDH tuple laws (`Assumptions.lean`).
  - These files are part of what the Part II statements mean. They are frozen, and the audit of section 2 covered version 3's use of them.
  - `Sanity/P2/LevelledCodecs.lean` is imported only by the proof helpers in `Lib/GInfraAlt/` and `Lib/GSecurity/`.
  - `P2` in a file or namespace name marks this shared model, all of which version 3 uses.
- **From Part I.**
  - The statements use 15 files of `LevelledHE/Defs/`, such as `HE.lean`, `LaneVotes.lean` and `Samplers.lean`. The proofs add four more: `Chain.lean`, `Closed.lean`, `Cycle.lean` and `SlotCost.lean`.
  - The proofs import 34 Part I helper files from `LevelledHE/Lib/`, among them `Main/Wrapper.lean`, `Lanes/BundleLaw.lean` and nine files of `Efficiency/`.
  - They also use the proved Part I labels `lem_hoeffding`, `lem_lane_votes_generic` and `lem_majority_selections`, and 12 files of `LevelledHE/Sanity/*.lean`.
- No Part II file imports a short-exponent file.

### Short-exponent part

- `LevelledHE/Defs/SE/`: 26 files, namespace `LevelledHE.SE`.
- The 49 statement files `LevelledHE/Statements/*_se_*.lean` and the 49 proof files `LevelledHE/Proofs/*_se_*.lean`.
- `LevelledHE/Sanity/SE/`: 12 files.
- The proof helpers: 205 files in 14 directories of `LevelledHE/Lib/`:
  - `SEInfra/`, `SEInfraAlt/`
  - `SEParams/`, `SEParamsAlt/`
  - `SEPairs/`, `SEPairsAlt/`
  - `SECircuit/`, `SECircuitAlt/`
  - `SELevelled/`, `SELevelledAlt/`
  - `SESecurity/`
  - `SEClosed/`
  - `SECycle/`, `SECycleAlt/`
- **From the earlier parts.** The short-exponent files import Part I's definitions and proved results, and they reuse a few Part II files: the parameter definitions `Defs/G/Params.lean` (with `Sanity/P2/Params.lean`), the dictionary `Lib/GRead/Dictionary.lean`, and some helpers in `Lib/GInfraAlt/`, `Lib/GRead/`, `Lib/GLevelled/` and `Lib/GClosed/`. They change none of these files.

## 8. Integrity of the frozen files

`FROZEN.sha256` lists, in `sha256sum` format, the 336 frozen files of this folder, with paths relative to it:

- the 144 statement files;
- all 115 files of `LevelledHE/Defs/`;
- all 71 files of `LevelledHE/Sanity/`;
- the 3 files of `scripts/`;
- `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`.

The development repository's inventory has three more lines, for maintenance scripts that are not shipped here: `scripts/manifest.py`, which regenerates the inventory, and `scripts/protect.py` and `scripts/scan.py`, which check it and the sources there. The hashes of 64 short-exponent files (15 in `Defs/SE/`, 49 statement files) differ from the development inventory because of the comment edits of section 1; every other line is identical to it.

```bash
cd lean
sha256sum -c FROZEN.sha256
```

- Every one of the 336 lines should end in `: OK`, and the exit status should be 0. On macOS, use `shasum -a 256 -c FROZEN.sha256` in place of `sha256sum -c FROZEN.sha256`.
- Proof files, `LevelledHE/Lib/`, `LevelledHE.lean` and the Markdown files are not frozen.

## 9. Declared readings and what is not formalised

`CORRESPONDENCE.md` records, label by label, how each Lean statement differs from its source text, if at all. The main items follow.

- **Modelling choices for Part I and the short-exponent part** ("Deviations that apply throughout", D1–D6):
  - Circuit adversaries become advised machines. The two models are related by simulation, and that equivalence is not proved in Lean (D1).
  - Running times are certified on multi-tape Turing machines, not on the paper's word RAM (D5).
  - The scheme syntax is cslib-frontier's, with AND/OR/NOT circuits, so Theorem 1's witness is a wrapper of the paper's construction (D6). The short-exponent schemes use the same wrapper conventions.
- **Declared readings of the short-exponent part** (the section "Short-exponent part", subsection "Declared readings and proposed deviations"):
  - Under D1, each advised machine is fixed before its cutoff. In the quantitative security theorem, and in the acyclic part of the key-cycle argument, one universal interpreter is fixed before the cutoff, with a time-and-advice budget R^128. Circuits up to size R^40 are covered. The source's rounded threshold on λ is read as sufficient, with the exact condition stated.
  - The games use literal draws below N² and fixed-width little-endian encodings. The remark on which samplers are meant uses the canonical prime lengths t(ℓ).
  - Running times follow D5 and D6: tape-machine clocks, including a clock in the full encoded input on every parsed evaluation key, and the D6 wrapper for the strict predicates.
  - `thm_se_security_quant` contains one clause of the Lean's own, which explains the range of ε: the security margin holds eventually for every constant exactly when 2/3 < ε. It is the clause amended in section 2.
- **Quantum circuit conventions** (D7 and C27, in the section "Shared quantum model (from the second version's Part II)", and restated with their cost for version 3 in the first row of the table "Model and action definitions" of "Part II of the third version (v3)"). In a Lean quantum circuit, an operation may be conditioned on an earlier measured bit being 0 or 1. In the paper it may be conditioned only on the bit being 1. Translating costs a factor of at most 14 in circuit size, so the paper's DDH at any exponent εA′ > εA gives the Lean DDH at εA.
- **Not formalised.**
  - In Part II (the section "Part II of the third version (v3)"):
    - Appendix F, the concrete group action from oriented supersingular curves. This covers 22 labels, including Proposition F.1. Theorems 3 and 4 are stated for every abstract action satisfying Definition 4.11.
    - The quantum FHE extension: Corollary 15.10 and its proof in Appendix G.
    - The compilation of the quantum evaluator into a fixed gate set ("Partial (L25)", section 4).
  - In the short-exponent part: the reduction of Assumption 1.1 to standard assumptions (DCR, DDH in the quadratic residues and short-exponent discrete logarithm) is not formalised. Theorem 5 is formalised from the Lean form of Assumption 1.1 (section 5).
- **Declared readings and stronger forms in version 3's Part II.** These rows are marked "reading N (L60)", "Declared" or "**Stronger.**" in the tables of the v3 section, for example the time bounds on supported keys and the defaults for malformed inputs. The short-exponent tables use the same markers.
- **Partial or exposition-only items in Part I.** These are `lem_efficiency`, `lem_chain` and `lem_lane_cost`, marked "Partial", and the rows of "Exposition outside the formal statements".
- **Decision codes.** Codes such as L25, L51, L60 or L73 refer to entries of the development decision log, which is not included. `CORRESPONDENCE.md` states the effect of each code where it is used.
- **Dead links.** Links in `CORRESPONDENCE.md` to `runs/`, `../notes/`, `../lean/` or `../paper-v2/` point to development files outside this snapshot.
