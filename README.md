# Fully Homomorphic Encryption from Circular Variants of DCR and LPN, or of Group-Action Diffie–Hellman

Aparna Gupte, Seyoon Ragavan, Vinod Vaikuntanathan (MIT)

This repository accompanies the paper. It holds:

| Folder | Contents |
|---|---|
| `lean/` | The Lean 4 formalisation of Part I and of Part II's schemes over an abstract group action: 95 labelled statements, among them Theorems 1–4, all proved with only the standard axioms. The library has been replayed by Lean's kernel checker. See `lean/README.md` for how to build it, what is formalised and how each Lean statement relates to the paper (`lean/CORRESPONDENCE.md`). |
| `scripts/` | The three Python scripts that compute the thresholds and cost counts quoted in the paper, with their outputs. See `scripts/README.md`. |
| `ci/` | The checks to run on the formalisation (build, audit of labels and axioms, kernel replay), and the kernel replay script. |
| `paper/` | The paper as PDF and its LaTeX source (added when the paper is released). |

The paper's Lean tags link to the formalisation at a fixed commit of this repository.

## License

The code in `lean/`, `scripts/` and `ci/` is under the MIT License (`LICENSE`). The paper in `paper/` is under the Creative Commons Attribution 4.0 International License (`paper/LICENSE`).
