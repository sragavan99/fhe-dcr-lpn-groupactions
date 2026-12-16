# Lean formalisation, version 3 of the paper: snapshot of 15 December 2026

## 1. What this is

This archive is a snapshot of the Lean 4 formalisation of the paper

> **Fully Homomorphic Encryption from Circular Variants of DCR and LPN, or of Group-Action Diffie–Hellman** (version 3).

It was taken on 15 December 2026 from commit `a1cce33a` of the development repository.

- **Its Lean files are those of the release freeze, commit `0f6a1940`.** The `LevelledHE/` tree, `LevelledHE.lean`, the Lake files, `STATUS.md`, `proved.txt`, `FROZEN.sha256` and `scripts/` are identical there.
- **Only documentation changed after the freeze.** The only shipped file that changed is `CORRESPONDENCE.md`, in documentation only.
- **The version 3 files are unchanged since version 3 became fully proved** (commit `4383f0ff`).

The folder holds three things:

- the commit's Lake package (library `LevelledHE`);
- four of the package's scripts in `scripts/`: the status audit and two helpers;
- the result files of the kernel replay in `replay/83447a6c/` (section 2).

Every file except this README is byte-identical to the commit. No file of the library was edited or removed. This README replaces the package's internal development README. Development records (run reports, audit reports, work briefs, drafting tools and two development scripts) are not included.

All paths below are relative to this folder.

The package covers both parts of version 3:

| Part | Where in the paper (version 3) | Lean labels | Status in this snapshot |
|---|---|---|---|
| **Part I**: levelled HE and FHE from DCR and LPN (classical) | Sections 5–11, Appendices A–E; Theorems 1 and 2 | 66 | **all 66 proved** |
| **Part II**: levelled HE and FHE from group-action Diffie–Hellman, with a quantum evaluator | Sections 12–17 and Appendix H; Theorems 3 and 4 (Appendices F and G are not formalised, section 9) | 29 (names contain `_g_`) | **all 29 proved**; statements frozen and audited |

The development project also held the second version's Part II (26 statements, never proved). It was removed before release. Version 3 still uses 24 files of `LevelledHE/Defs/P2/` and 9 of `LevelledHE/Sanity/P2/`: the quantum model it shares with the second version (section 7).

## 2. Status

**Version 3 is fully proved (95 of its 95 labels), and Lean's kernel checker has replayed the whole library.** That is 66 of 66 labels in Part I and 29 of 29 in Part II.

- `STATUS.md` says "95 of 95 labels proved", and `proved.txt` lists the same 95 labels. There are no open labels.
- `scripts/audit.py` generated `STATUS.md`. It runs `scripts/Audit.lean` on the built library (section 3). Under that audit, a label is **proved** when three conditions hold:
  - the theorem `LevelledHE.<label>` exists;
  - its type is exactly `LevelledHE.Statements.<label>`;
  - it depends on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. In particular it does not depend on `sorryAx`, so no `sorry` lies anywhere beneath it.
- The audit fails in any of these cases:
  - a label is missing or has the wrong type;
  - any constant of the project depends on another axiom or declares one;
  - any constant outside the modules `LevelledHE.Proofs.*` contains `sorry`;
  - a label listed in `proved.txt` is not proved.
- **There is no `sorry` in the project.** A text search of every Lean file of the library (`LevelledHE/` and `LevelledHE.lean`) finds neither `sorry` nor `sorryAx`. Elsewhere the word occurs only in `scripts/`, in the header of `proved.txt` and in this README. The audit checks for it, and the stub generator `scripts/stubs.py` writes it into new stubs.
- **Kernel replay.** Lean's `leanchecker` (toolchain `leanprover/lean4:v4.37.0-rc2`) replayed all 1041 modules of `LevelledHE`.
  - It ran one module per process, 6 at a time, at commit `83447a6c` of the development repository.
  - That commit's `LevelledHE/` tree (`6a0211fc87994d46ff3ebc1486f9c98f3a848f8b`) is identical to this snapshot's.
  - All 1041 modules replayed in the first pass, and none had to be retried. The summary ends "REPLAY OK: all 1041 modules replayed by the kernel".
  - Wall time was 10 minutes. The peak memory of a single module was 5.5 GB (5496 MB, `LevelledHE.Lib.GClosed.DecWhole`).
  - Mathlib and cslib-frontier were not replayed: their compiled files are taken as built. `leanchecker` without `--fresh` replays a module's own declarations on top of its imports.
  - The results are in `replay/83447a6c/`:
    - `summary.txt`, the summary;
    - `pass1.tsv`, one line per module with module, exit status, seconds and peak memory in MB;
    - `pass2.tsv`, the retry pass, which is empty.
  - An earlier replay, at commit `18ca702e` before the second version's Part II was removed, covered 1108 modules with the same result; its files are not included.
- **Frozen.**
  - The statement layer of version 3's Part II, together with the shared quantum model, was frozen before its proofs landed (freeze F7 of the development log). Part I's statements had been frozen earlier.
  - The release freeze, commit `0f6a1940`, froze the project again after the removal. Among the shipped files, this snapshot's commit `a1cce33a` differs from it only in the documentation file `CORRESPONDENCE.md`.
  - `FROZEN.sha256` records the hashes of the frozen files (section 8).
- **Version 3's Part II statements were audited.**
  - Before the freeze, reviewers who had not drafted the statement layer of Part II audited it against the frozen text of version 3. The layer consists of `LevelledHE/Defs/G/`, the 29 statement files and `LevelledHE/Sanity/G/`, together with version 3's use of the definitions it shares with the second version (section 7).
  - An earlier round raised one blocking finding, which was fixed. The final round found no blocking issue and asked for no change before the freeze.
  - All files under `LevelledHE/Defs/`, `LevelledHE/Sanity/` and `LevelledHE/Statements/` are byte-identical to the files at the commit that the final round audited. Neither the proofs nor the removal of the second version's Part II, which only deleted files, changed any of them.
- **Part I's statements were audited too.**
  - **The 54 original statements** had an internal pre-pass and an external audit (gate P1) before their freeze. Neither round found a blocking or major issue.
  - **The 12 statements added at the paper's re-freeze** had an internal pre-pass before their freeze, which found no blocking or major issue. They then had an external audit at release (gate P1a).
    - That external audit found no blocking or major issue.
    - Its only minor finding concerns the strength of one sanity check, not any statement. The check does not confirm that a hybrid step redraws a masked vector over the position's own field. The definition does this correctly.
    - The finding was recorded without changing the release.
  - The statement files audited in both external rounds are byte-identical to this snapshot's.
  - **So every statement of version 3 has had an external audit.**

### How statements and proofs appear in Lean

- A paper label such as `lem:g-phase` corresponds to the statement file `LevelledHE/Statements/lem_g_phase.lean`. That file defines `LevelledHE.Statements.lem_g_phase` as a `def … : Prop`. Its docstring cites the paper text and states any declared deviation.
- The proof is in `LevelledHE/Proofs/lem_g_phase.lean`, as `theorem lem_g_phase : Statements.lem_g_phase` inside `namespace LevelledHE`, so its full name is `LevelledHE.lem_g_phase`. All 95 labels follow this pattern.
- To check what is claimed, read the `def` in `Statements/`. To check that it is proved, look at the theorem of the same name in `Proofs/` or run the audit (section 3).

## 3. How to build

Building was **not** re-run for this snapshot. The configuration and commands below come from the package's own files.

This exact content was built in the development repository on 15 December 2026. The replay script behind `replay/83447a6c/` stops unless `lake build` has completed successfully, and that commit's Lean and Lake files are identical to this snapshot's.

- Toolchain: `leanprover/lean4:v4.37.0-rc2` (`lean-toolchain`).
- Dependency: cslib-frontier at commit `cb77c89a31b2e9be9821f394aa5cc5d861b1dc4d` (`lakefile.toml`). Through it, the package uses cslib `25276c4f` and Mathlib `0c200c9b`. `lake-manifest.json` pins every revision.
- All Lean files use Lean's module system (`module` headers, `public import`, exposed public sections), as cslib-frontier does.

```bash
cd levelled-he-v3-lean-snapshot
lake env true                                                  # fetches the dependencies at the revisions in lake-manifest.json
(cd .lake/packages/cslib-frontier && scripts/cache/ensure.sh)  # the dependency's own script: restores prebuilt build caches
lake build
```

- The build caches take about 12 GB. The cache step is optional. Without it, Mathlib and cslib-frontier are compiled from source.
- Do not run `lake update`. It may change `lake-manifest.json`, which is frozen.
- The root module `LevelledHE.lean` imports all 1041 library files, so `lake build` checks everything.
- Expect no `declaration uses 'sorry'` warning, since the project contains no `sorry`.

### Checking the status yourself

The audit needs neither git nor the development repository.

```bash
cd levelled-he-v3-lean-snapshot
python3 scripts/audit.py --status STATUS.check.md      # after `lake build`; runs `lake env lean scripts/Audit.lean`
diff STATUS.md STATUS.check.md
```

- **`audit.py`** prints one `FAIL` line per problem, then a summary. The expected summary is `audit: 95 labels, 95 proved, 0 problems`, with exit status 0.
  - Without `--status`, it overwrites `STATUS.md`. The command above writes to a separate file so that the shipped one can be compared; the `diff` should print nothing.
  - `scripts/Audit.lean` is the Lean side of the audit. It is not part of the library.
- **Other scripts.** `scripts/manifest.py` (which wrote `FROZEN.sha256` and imports a development script not shipped here, so it does not run in this snapshot) and `scripts/stubs.py` (which wrote the proof stubs and `LevelledHE.lean`) are development helpers that readers do not need.

### Replaying the kernel check yourself

After `lake build`, the following command replays each of the 1041 modules of `LevelledHE` with Lean's `leanchecker`, one module per process, 6 at a time. It needs no git.

```bash
cd levelled-he-v3-lean-snapshot
find LevelledHE -name '*.lean' | sed -e 's|\.lean$||' -e 's|/|.|g' | sort | xargs -P 6 -I{} sh -c 'lake env leanchecker {} > /dev/null 2>&1 || echo "FAILED {}"'
```

- **Expected output: nothing at all.** Each module that does not replay prints one `FAILED <module>` line. A module killed for lack of memory also shows up this way, so rerun such a module on its own.
- **Memory.** Each process needs up to about 5.5 GB; the largest module peaked at 5.5 GB in the recorded replay. Six at a time therefore needs about 33 GB. Lower `-P` on a smaller machine.
- **What it covers.** Like the recorded replay, it checks the library's own declarations on top of the built Mathlib and cslib-frontier.
- **Safety.** Module names contain only letters, digits, `_` and `.`, so substituting them into the `sh -c` command is safe.

## 4. Main theorems

The paper's headline results are Theorems 1–4. The Lean statements are existential or universal propositions over the definitions of section 6. All four are proved.

| Paper (version 3) | Lean statement | Statement file | Status | In plain words |
|---|---|---|---|---|
| **Theorem 1** (`thm:p1-levelled`) | `LevelledHE.Statements.thm_p1_levelled` | `LevelledHE/Statements/thm_p1_levelled.lean` | **proved**: `LevelledHE.thm_p1_levelled` in `LevelledHE/Proofs/thm_p1_levelled.lean` | If DCR (exponent εD) and LPN (exponent εL, noise rate n^−δ) hold with min(εD, εL) > (1−δ)/2, then for each admissible rational θ there is a strict levelled HE scheme for Boolean circuits. It is IND-CPA secure with the evaluation key public, correct at every input arity, and its ciphertexts have at most B·log^(θ+2) λ bits. |
| **Theorem 2** (`thm:p1-fhe`) | `LevelledHE.Statements.thm_p1_fhe` | `LevelledHE/Statements/thm_p1_fhe.lean` | **proved**: `LevelledHE.thm_p1_fhe` in `LevelledHE/Proofs/thm_p1_fhe.lean` | If Part I's key-cycle assumption holds at a template (α, θ, δ′), there is a compact FHE scheme. It is multi-hop correct, IND-CPA secure with the evaluation key public, and its ciphertexts have at most B·log^(θ+2) λ bits. |
| **Theorem 3** (`thm:g-levelled`) | `LevelledHE.Statements.thm_g_levelled` | `LevelledHE/Statements/thm_g_levelled.lean` | **proved**: `LevelledHE.thm_g_levelled` in `LevelledHE/Proofs/thm_g_levelled.lean` | Fix any effective group action of prime order `F`. The explicit scheme `levelledScheme F` has a strict secret-key length and a uniformly negligible correctness error. If `F` also satisfies DDH at some exponent εA > 0, the scheme is a levelled HE scheme with a quantum evaluator (`IsQuantumLevelledHE`). Its ciphertexts then have (log λ)^O(√(log log λ)) bits, and it is IND-CPA secure against quantum adversaries with quantum advice. |
| **Theorem 4** (`thm:g-fhe`) | `LevelledHE.Statements.thm_g_fhe` | `LevelledHE/Statements/thm_g_fhe.lean` | **proved**: `LevelledHE.thm_g_fhe` in `LevelledHE/Proofs/thm_g_fhe.lean` | Fix any effective group action of prime order `F` that satisfies Part II's key-cycle assumption. The explicit scheme `closedScheme F` is an FHE scheme with a quantum evaluator (`IsQuantumFHE`). It is multi-hop correct (`QuantumMultiHopCorrect`), and its ciphertexts have at most B·(log λ)^(K·√(log log λ)) bits, hence λ^o(1) bits. |

Notes.

- **Pinned schemes.** Theorems 3 and 4 are stated about the explicit constructions `LevelledHE.G.levelledScheme` and `LevelledHE.G.closedScheme`, not about some scheme that merely exists. Theorems 1 and 2 are existential. Their proofs build the witnesses as wrappers of the Part I constructions: `LevelledHE.Lib.Main.wrappedScheme` in `LevelledHE/Lib/Main/Wrapper.lean`, and the closed scheme `LevelledHE.Lib.FHE.closedScheme` in `LevelledHE/Lib/FHE/ClosedWrapper.lean`.
- **Efficiency is stated at procedure level.** In Theorems 3 and 4, the efficiency of the quantum evaluator is declared *partial*. The statements bound the evaluator's procedure (classical builder, controller, qubits and operations). Compiling it into a fixed gate set with a size bound is not formalised. See "Partial (L25)" in `CORRESPONDENCE.md`. The audit judged Theorems 3 and 4, and the efficiency lemmas `lem_g_efficiency` and `lem_g_closed_efficiency`, weaker than the paper only in this declared efficiency content and, for the levelled scheme, in how key generation's cost grows with the depth (reading 2 of L60).
- **Which paper text is cited.**
  - The Lean docstrings cite the frozen paper text.
    - For Part II they cite `paper-v3 <file>.tex at 42f397fa`.
    - For Part I they cite `paper-v2 … at f8b6d4a6` or `at f625dadd`. These are the second version's source files, from which version 3 typesets Part I, so Part I's labels are the same in both versions.
  - The theorem, assumption and definition numbers in this README come from the version 3 source at the snapshot commit. They are the same as in the version 3 text frozen at `42f397fa`.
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

Notes.

- **Namespaces matter.** The two `KeyCycleAssumption`s, `LevelledHE.KeyCycleAssumption` and `LevelledHE.G.KeyCycleAssumption`, are different definitions.
- **Other hypotheses of the theorems.**
  - Theorems 1 and 2 also take the paper's numeric conditions on the exponents.
  - Theorem 2 also requires that (α, θ, δ′) be a template. This is `LevelledHE.IsTemplate` in `LevelledHE/Defs/Template.lean`, Definition 8.1 in the paper.
  - In Theorem 3, the DDH hypothesis appears inside the statement, as `∀ εA : ℝ, DDHAssumption F εA → IsQuantumLevelledHE E width`. The clauses before it carry no assumption. They give the key-generation equation, the strict key length, the bound on `width` and uniform correctness. Compactness with respect to `width` is part of `IsQuantumLevelledHE`.
- **The group action is not an assumption.** It is the structure `LevelledHE.G.ActionFamily` in `LevelledHE/Defs/G/Family.lean`, Definition 4.11 in the paper. Its fields carry that definition's requirements: polynomial-time Setup, Act and Coh, and the failure bounds. Theorems 3 and 4 quantify over every `F : ActionFamily`.
- **Adversary models.**
  - Part I's assumptions are stated against advised classical machines, `LevelledHE.AdvisedTest` in `LevelledHE/Defs/Adversary.lean`, in place of circuits (deviation D1 in `CORRESPONDENCE.md`).
  - Part II's assumptions are stated against quantum circuits with quantum advice, `LevelledHE.P2.QuantumTest` in `LevelledHE/Defs/P2/Quantum.lean` (convention D7).
- **Where the DDH game is defined.** The tuple laws of the DDH game come from the shared quantum model's file `LevelledHE/Defs/P2/Assumptions.lean` (section 7), as `LevelledHE.P2.encodeGADH`, `LevelledHE.P2.gadhReal` and `LevelledHE.P2.gadhRandom`.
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

## 7. Map of the package

```
README.md             this file
lakefile.toml         Lake configuration (frozen)
lean-toolchain        Lean version (frozen)
lake-manifest.json    pinned dependency revisions (frozen)
.gitignore            from the package
LevelledHE.lean       root module; imports all 1041 library files
CORRESPONDENCE.md     paper ↔ Lean correspondence: deviations, declared readings, per-label notes
STATUS.md             status of all 95 labels (written by scripts/audit.py)
proved.txt            the 95 proved labels
FROZEN.sha256         SHA-256 hashes of the frozen files (section 8)
scripts/              status audit and helper scripts (4 of the 6 frozen script files; section 3)
replay/83447a6c/      kernel replay result: summary.txt, and pass1.tsv with one line per module (pass2.tsv, the retry pass, is empty); section 2
LevelledHE/
  Defs/        definitions and assumptions (89 files, frozen)
  Statements/  one file per paper label, a `def … : Prop` (95 files, frozen)
  Proofs/      one file per label, the proof (95 files)
  Sanity/      machine-checked sanity checks of the definitions and statements (59 files, frozen)
  Lib/         helper lemmas of the proofs (703 files: 402 for Part I, 301 for Part II)
```

`LevelledHE.lean` imports every one of the 1041 Lean files under `LevelledHE/`. No file imports a project module that is missing.

### Part I: shared by both versions of the paper

- `LevelledHE/Defs/*.lean` and `LevelledHE/Defs/Amend/` (29 files together).
- The 66 statement files and 66 proof files of the labels without `_g_` in their names.
- `LevelledHE/Sanity/*.lean` and `LevelledHE/Sanity/Amend/` (33 files together).
- 402 files in the 56 directories of `LevelledHE/Lib/` whose names do not start with `G`.
- Together these are 596 files. They import nothing else from the project: no Part I file imports a Part II file.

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

## 8. Integrity of the frozen files

`FROZEN.sha256` lists, in `sha256sum` format, 252 frozen files with paths relative to this folder. 250 of them are in this snapshot:

- the 95 statement files;
- all 89 files of `LevelledHE/Defs/`;
- all 59 files of `LevelledHE/Sanity/`;
- 4 of the 6 files of `scripts/`;
- `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`.

The two remaining lines name development scripts that are not included in the snapshot. The command below skips them:

```bash
cd levelled-he-v3-lean-snapshot
grep -v -e '  scripts/protect.py$' -e '  scripts/scan.py$' FROZEN.sha256 | sha256sum -c -
```

- Every one of the 250 lines should end in `: OK`, and the exit status should be 0. On macOS, use `shasum -a 256 -c -` in place of `sha256sum -c -`.
- Proof files, `LevelledHE/Lib/`, `LevelledHE.lean` and the Markdown files are not frozen.

## 9. Declared readings and what is not formalised

`CORRESPONDENCE.md` records, label by label, how each Lean statement differs from the paper, if at all. The main items follow.

- **Modelling choices for Part I** ("Deviations that apply throughout", D1–D6):
  - Circuit adversaries become advised machines. The two models are related by simulation, and that equivalence is not proved in Lean (D1).
  - Running times are certified on multi-tape Turing machines, not on the paper's word RAM (D5).
  - The scheme syntax is cslib-frontier's, with AND/OR/NOT circuits, so Theorem 1's witness is a wrapper of the paper's construction (D6).
- **Quantum circuit conventions** (D7 and C27, in the section "Shared quantum model (from the second version's Part II)", and restated with their cost for version 3 in the first row of the table "Model and action definitions" of "Part II of the third version (v3)"). In a Lean quantum circuit, an operation may be conditioned on an earlier measured bit being 0 or 1. In the paper it may be conditioned only on the bit being 1. Translating costs a factor of at most 14 in circuit size, so the paper's DDH at any exponent εA′ > εA gives the Lean DDH at εA.
- **Not formalised in version 3** (the section "Part II of the third version (v3)"):
  - Appendix F, the concrete group action from oriented supersingular curves. This covers 22 labels, including Proposition F.1. Theorems 3 and 4 are stated for every abstract action satisfying Definition 4.11.
  - The quantum FHE extension: Corollary 15.10 and its proof in Appendix G.
  - The compilation of the quantum evaluator into a fixed gate set ("Partial (L25)", section 4).
- **Declared readings and stronger forms in version 3.** These rows are marked "reading N (L60)", "Declared" or "**Stronger.**" in the tables of the v3 section, for example the time bounds on supported keys and the defaults for malformed inputs.
- **Partial or exposition-only items in Part I.** These are `lem_efficiency`, `lem_chain` and `lem_lane_cost`, marked "Partial", and the rows of "Exposition outside the formal statements".
- **Decision codes.** Codes such as L25, L51 or L60 refer to entries of the development decision log, which is not included. `CORRESPONDENCE.md` states the effect of each code where it is used.
- **Dead links.** Links in `CORRESPONDENCE.md` to `runs/`, `../notes/`, `../lean/` or `../paper-v2/` point to development files outside this snapshot.
