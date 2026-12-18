# Fully Homomorphic Encryption from Circular Variants of DCR and LPN, or of Group-Action Diffie–Hellman

Aparna Gupte (MIT), Seyoon Ragavan (MIT), Vinod Vaikuntanathan (MIT & RESI)

Posted on Hexagon as [2612.02770](https://hexagonmath.org/2612.02770).

This repository accompanies the paper, which is included as [`paper/fhe-dcr-lpn-groupactions.pdf`](paper/fhe-dcr-lpn-groupactions.pdf). It holds:

| Folder | Contents |
|---|---|
| `lean/` | The Lean 4 formalisation of Part I, of Part II's schemes over an abstract group action, and of the short-exponent update (Section 1.3): 144 labelled statements, among them the six main theorems, all proved with only the standard axioms. The library has been replayed by Lean's kernel checker. See `lean/README.md` for how to build it, what is formalised and how each Lean statement relates to the paper (`lean/CORRESPONDENCE.md`). |
| `scripts/` | The three Python scripts that compute the thresholds and cost counts quoted in the paper, with their outputs. See `scripts/README.md`. |
| `ci/` | The kernel replay script (`ci/replay.sh`). GitHub Actions runs the checks on the formalisation on every push, from `.github/workflows/ci.yml`: no `sorry` in the sources, a build in which any warning fails, the audit of labels and axioms, and the kernel replay. |
| `paper/` | The paper as PDF, its LaTeX source (`paper/source/`), and `paper/labels.json`, which maps the paper's labels to the numbers and pages the PDF prints and to their Lean names. |

## The paper and this repository

`paper/labels.json` lists every labelled result, definition and section of the PDF with the number, title and page the PDF prints. For each result and definition it also gives the Lean name and the tag the PDF shows, if any. It records the PDF's SHA-256 and the commit of this repository that the tags link to (`lean_commit`).

- **From the paper to Lean.** Each formalised result and definition in the PDF has a green tag after its heading, such as `Lean: thm_p1_levelled ↗ · proof ↗`. The first link opens the Lean statement, the second its proof. `Lean, partial` marks a result of which the Lean states a part or a weaker form, and `Lean, variant` a definition that the Lean states differently in a way a reader should know. The paragraph "Formalisation in Lean" at the end of Section 1.6 of the paper says what these differences are, and `lean/CORRESPONDENCE.md` gives the details. The links go to a fixed commit of this repository, so they keep working as the repository changes.
- **From Lean to the paper.** For the proved results in the table below, the Lean name is the paper label with `:` and `-` replaced by `_`; the tags of definitions, assumptions and constructions give their Lean names directly. For example, `lem:g-phase` (Lemma 13.8) is stated as `LevelledHE.Statements.lem_g_phase` in `lean/LevelledHE/Statements/lem_g_phase.lean` and proved as `LevelledHE.lem_g_phase` in `lean/LevelledHE/Proofs/lem_g_phase.lean`. The table below gives each proved result by its number and page in the PDF.

## What is proved

97 results of the paper are stated and proved in Lean. "(partial)" marks the results that carry a partial tag.

| Paper | Title | Page | Lean name |
|---|---|---|---|
| Theorem 1 | Levelled homomorphic encryption from DCR and LPN | 2 | `thm_p1_levelled` |
| Theorem 2 | Fully homomorphic encryption from the key-cycle assumption | 3 | `thm_p1_fhe` |
| Theorem 3 | Levelled homomorphic encryption from group-action Diffie–Hellman, with a quantum evaluator (partial) | 4 | `thm_g_levelled` |
| Theorem 4 | Fully homomorphic encryption from a key cycle of one action secret, with a quantum evaluator (partial) | 5 | `thm_g_fhe` |
| Theorem 5 | Levelled homomorphic encryption from short-exponent DDH, announced; proof in preparation for a later revision | 7 | `thm_se_levelled` |
| Theorem 6 | Fully homomorphic encryption from a key cycle of short-exponent DDH, announced; proof in preparation for a later revision | 8 | `thm_se_fhe` |
| Lemma 4.13 | Hoeffding's inequality [Hoe63, Theorem 2] | 40 | `lem_hoeffding` |
| Lemma 4.14 | Chernoff bounds [MU05, Theorem 4.4 and Corollary 4.6] | 40 | `lem_chernoff` |
| Lemma 4.15 | From lanes to bundles | 41 | `lem_lane_votes_generic` |
| Lemma 4.16 | Majority of selections | 42 | `lem_majority_selections` |
| Lemma 5.1 | Paillier encryption | 43 | `lem_paillier` |
| Lemma 5.3 | Integer representatives | 46 | `lem_rep` |
| Lemma 5.4 | Checksums | 47 | `lem_checksum` |
| Lemma 5.5 | The Chinese remainder theorem with a bound | 47 | `lem_crt_identity` |
| Lemma 6.2 | Polynomial representation | 48 | `lem_poly` |
| Lemma 6.3 | Size of the dictionary | 49 | `lem_dictionary_count` |
| Lemma 6.5 | The read | 50 | `lem_masked_read` |
| Lemma 6.6 | Lifted reads and residue polynomials | 51 | `lem_residue_poly` |
| Lemma 6.7 | Interval failures | 51 | `lem_interval_failure` |
| Lemma 6.9 | Decryption as a bounded lift | 53 | `lem_bounded_lift` |
| Lemma 7.2 | One slot | 54 | `lem_one_slot` |
| Lemma 7.3 | Error recurrence | 56 | `lem_recurrence` |
| Lemma 8.4 | Admissibility | 60 | `lem_admissible` |
| Lemma 8.5 | The exponent window | 61 | `lem_window` |
| Lemma 8.6 | Asymptotics of the parameters | 61 | `lem_param_asymptotics` |
| Lemma 8.7 | The decryption circuit | 62 | `lem_dec_circuit` |
| Lemma 8.9 | One lane | 65 | `lem_one_lane` |
| Lemma 8.10 | Lanes and votes | 65 | `lem_lanes` |
| Lemma 8.11 | Cost of one slot | 66 | `lem_slot_cost` |
| Lemma 8.12 | Efficiency (partial) | 67 | `lem_efficiency` |
| Theorem 8.13 | Correctness, compactness and efficiency (partial) | 67 | `thm_levelled_correct` |
| Lemma 9.1 | Syndrome form | 69 | `lem_syndrome` |
| Lemma 9.2 | Weight cap | 69 | `lem_weight_cap` |
| Lemma 9.3 | From LPN samples to a masked exponent | 69 | `lem_samples_to_mask` |
| Lemma 9.4 | One mask hybrid | 70 | `lem_mask_hybrid` |
| Lemma 9.5 | One Paillier hybrid (partial) | 71 | `lem_paillier_hybrid` |
| Lemma 9.6 | The chain of secrets (partial) | 72 | `lem_chain` |
| Lemma 9.7 | Exact draws suffice | 73 | `lem_exact_draws` |
| Lemma 9.8 | One step of the chain | 73 | `lem_chain_step` |
| Theorem 9.9 | Security of the levelled scheme | 74 | `thm_levelled_secure` |
| Lemma 10.3 | Derived encryptions of the key bits | 77 | `lem_derived_bits` |
| Lemma 10.5 | Decoding with the bits of D^(Q)_N | 78 | `lem_decode_dq` |
| Lemma 10.6 | One closed lane | 79 | `lem_closed_lane` |
| Lemma 10.7 | Correctness of one evaluation | 79 | `lem_closed_correct` |
| Lemma 10.8 | Multi-hop correctness | 80 | `lem_multihop` |
| Lemma 10.10 | The key-cycle game and the IND-CPA experiment | 82 | `lem_cycle_game` |
| Lemma 10.11 | Efficiency of the closed scheme | 83 | `lem_closed_efficiency` |
| Proposition 10.12 | The scheme without the monomial encryptions | 83 | `rem_acyclic_part` |
| Lemma 10.13 | Hardwired auxiliary data | 84 | `lem_hardwire` |
| Proposition 12.1 | A published description | 90 | `rem_g_published_pp` |
| Lemma 12.2 | The coherent action | 93 | `lem_g_implement` |
| Lemma 12.4 | Parameters | 95 | `lem_g_params` |
| Lemma 13.3 | Estimating a label | 97 | `lem_g_estimate` |
| Lemma 13.4 | The label of one trial | 97 | `lem_g_label` |
| Lemma 13.5 | Phase fusion | 98 | `lem_g_cnot` |
| Lemma 13.7 | The accumulator | 99 | `lem_g_accumulator` |
| Lemma 13.8 | Phase sampling and fusion | 100 | `lem_g_phase` |
| Lemma 14.2 | One lane | 103 | `lem_g_lane` |
| Lemma 14.3 | The top bit over 𝔽 _2 | 104 | `lem_g_binary` |
| Lemma 14.4 | The gate over 𝔽 _2 | 104 | `lem_g_expand` |
| Lemma 14.5 | Multiplication by one predicate | 105 | `lem_g_predicate` |
| Lemma 14.6 | The gate polynomial | 105 | `lem_g_gate` |
| Lemma 14.7 | Sizes | 106 | `lem_g_sizes` |
| Lemma 15.2 | Lengths and running times (partial) | 109 | `lem_g_efficiency` |
| Lemma 15.3 | One lane of a node | 111 | `lem_g_node` |
| Claim 15.4 | — | 112 | `cl_g_tagged` |
| Lemma 15.5 | Correctness | 112 | `lem_g_correct` |
| Lemma 15.6 | One Diffie–Hellman step | 114 | `lem_g_hybrid` |
| Lemma 15.7 | Security (partial) | 114 | `lem_g_secure` |
| Lemma 16.3 | Lengths and running times of the closed scheme (partial) | 121 | `lem_g_closed_efficiency` |
| Lemma 16.4 | Good closed keys | 122 | `lem_g_closed_good` |
| Lemma 16.5 | One closed lane | 122 | `lem_g_closed_lane` |
| Lemma 16.6 | Correctness of one evaluation | 123 | `lem_g_closed_correct` |
| Lemma 16.7 | Multi-hop correctness | 124 | `lem_g_multihop` |
| Lemma 16.9 | The key-cycle game and the IND-CPA experiment | 126 | `lem_g_cycle_game` |
| Proposition 16.10 | The acyclic part | 127 | `prop_g_acyclic_part` |
| Lemma A.1 | Products of small primes | 146 | `lem_primorial` |
| Lemma A.2 | Primes in dyadic intervals | 146 | `lem_dyadic_primes` |
| Lemma A.3 | The prime searches | 146 | `lem_prime_counts` |
| Lemma A.4 | Samplers | 147 | `lem_samplers` |
| Lemma B.1 | Levelling | 149 | `lem_levelize` |
| Lemma B.2 | Addition and comparison | 150 | `lem_adder` |
| Lemma B.3 | Multiplication | 150 | `lem_multiplier` |
| Lemma B.4 | The decoder | 150 | `lem_decoder` |
| Lemma B.5 | Majority of 33 bits | 151 | `lem_majority` |
| Lemma C.1 | Bit lengths in a slot | 153 | `lem_slot_bits` |
| Lemma C.2 | Computing the parameters | 154 | `lem_param_cost` |
| Lemma C.3 | Cost of one lane (partial) | 154 | `lem_lane_cost` |
| Lemma D.1 | Prefix lemma | 156 | `lem_prefix` |
| Lemma D.2 | Column test | 157 | `lem_column_test` |
| Lemma D.3 | Support test | 159 | `lem_support_test` |
| Lemma D.4 | Compression variance | 160 | `lem_compression_variance` |
| Lemma D.5 | Reuse of one batch | 160 | `lem_batch_reuse` |
| Lemma D.6 | Validation | 161 | `lem_validation` |
| Lemma D.8 | Size of the amplifier (partial) | 162 | `lem_amplifier_size` |
| Lemma D.9 | Amplification with one batch (partial) | 162 | `lem_amplification` |
| Proposition E.1 | Exponent-bit circular security (partial) | 164 | `rem_implies_kdm` |

The Lean also proves the 47 further statements of the short-exponent part behind Theorem 5 and Theorem 6, named by labels `se-…` that the paper does not yet number (their Lean names contain `_se_`); their written proofs are in preparation for a later revision of the paper.

Each proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the formalisation contains no `sorry`; `lean/README.md` says how to check both. The PDF also tags 33 definitions, assumptions and constructions (9 of them as variants), which `paper/labels.json` lists. What is not formalised is listed in the paragraph "Formalisation in Lean" of the paper and in `lean/README.md`.

## Versions

- **Version 3** (17 December 2026). An update announcing a new result, in the abstract and the new Section 1.3: a variant of the first construction with ElGamal-type encryption gives levelled homomorphic encryption from short-exponent DDH over the units modulo N² alone (Theorem 5, under Assumption 1.1), and fully homomorphic encryption from a key cycle of this scheme (Theorem 6, under Assumption 1.2). Both assumptions are stated in Lean and both theorems are proved there; their written proofs are in preparation for a later revision. Section 11.2, Section 1.6 with its paragraph "Formalisation in Lean", and the Statement on AI Use are updated to match. The Lean formalisation is extended to 144 labelled statements, all proved; its files for Parts I and II are unchanged.
- **Version 2** (16 December 2026). Corrections after a clean-room audit of the efficiency claims. Construction 16.2: Eval now reduces the weights of each operand with the tag 1 modulo Q before using it, so that the results on lanes apply to it; the proof of Lemma 16.3 notes this step. Section 15.1 and the proof of Lemma 15.2: the dictionary is listed in time J·poly(b), which is polynomial in λ, rather than computed in time polynomial in b. No theorem or lemma statement and no running time changes. The Lean formalisation is unchanged; its closed evaluator already reduced the weights.
- **Version 1** (16 December 2026). First release.

## License

The code in `lean/`, `scripts/`, `ci/` and `.github/` is under the MIT License (`LICENSE`). The paper in `paper/` is under the Creative Commons Attribution 4.0 International License (`paper/LICENSE`).
