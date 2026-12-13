# Erdős Problem #142, lower variant, from the quasipolynomial Szemerédi bound

**Credit.** The analytic input is OpenAI's: [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) (commit `0a7d702`) proves quasipolynomial bounds for sets of integers without k-term arithmetic progressions, `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`. This repository adds a Lean 4 proof of the formal-conjectures statement `erdos_142.variants.lower` from that theorem.

**Statement.** `r k N` is the largest size of a subset of {1, …, N} with no non-trivial k-term arithmetic progression. Definitions and statement are from formal-conjectures (`ErdosProblems/142.lean` and `Combinatorics/AP/Basic.lean`, commit `80b5e12`), verbatim.

| Theorem | Statement | Axioms |
|---|---|---|
| `Erdos142.erdos_142.variants.lower` | for every k > 1, r k N = o(N / log N) | propext, Classical.choice, Quot.sound |

Scope: this variant only. The main problem `erdos_142` (an asymptotic formula for r k N) and the variants `isTheta` and `three` stay open.

**Proof.** `Transfer.lean`: a set with no non-trivial k-term progression in the formal-conjectures sense has no progression a, a + d, …, a + (k − 1)d with d > 0, so r k N is at most the extremal number for length max k 3. The openai/math theorem bounds that number by C N exp(−c (log log N)^(1+η)), which is at most C N / (log N)² for large N. `Solution.lean` applies `manuscriptQuantitativeDensityTheorem`.

**Files.** `Challenge.lean` (statement), `Solution.lean` (proof), `Defs.lean` (the formal-conjectures definitions, with the text and imports of `Challenge.lean`), `Transfer.lean`, and the import closure of `OAI.Combinatorics.Progressions.Results.Conclusions` under `OAI/` (4,136 files from openai/math, with `SHA256SUMS`, `SHA256SUMS.upstream` and `LICENSE`). `OAI/PATCHES.md` lists the changes for this toolchain: module form for every file, one build option, and proof-only changes to single files. No statement changes.

**Build.** Lean v4.35.0-rc2, Mathlib `065356127b1d`:

    lake exe cache get
    lake build

**License.** Apache-2.0. `OAI/` is Apache-2.0 (`OAI/LICENSE`). The definitions and the statement in `Challenge.lean` and `Defs.lean` are from formal-conjectures, Apache-2.0.
