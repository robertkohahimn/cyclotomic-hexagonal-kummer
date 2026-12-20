# Optimal Cyclotomic, Pentagonal, and Hexagonal Kummer Covers for the Spectral Height Inequality

*Minh Khoa Pham*

**Preprint (Paper III)**, certified 55-digit verification scripts, 100% deterministic finite sequence certificates (up to 200 digits, zero probabilistic primality tests), and Lean 4 / Mathlib formalization extending the spectral height inequality of OpenAI's December 14, 2026 preprint `[EMW26, Theorem 3.5]` across the complete atlas of cyclotomic Kummer covers.

> **Assumption & Independence Status:** Every main theorem and corollary in Sections 2–6 and Theorem 7.1 explicitly assumes OpenAI's unrefereed December 14, 2026 preprint *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* (`[EMW26, Theorem 3.5]`, together with its auxiliary `[EMW26, Lemma 2.7 and Lemmas 15.8–15.12]`), whereas Theorem 7.3 (Erdős #137) is a separate elementary deduction directly assuming `[EMW26, Theorems 1.1 & 1.2(ii)]` (incorporating the Chebyshev/$N=12$ cover and finite-range verification of `[EMW26]`). **Zero reliance on `[Beal26]`.**

---

## The Atlas of Optimal Cyclotomic Kummer Covers (Theorem 2.2)

Across all even $`M \ge 4`$ with $`K = \mathbb{Q}(\zeta_M)`$, $`F = \mathbb{Q}(\zeta_M)^+`$, $`f = \varphi(M)/2`$, and coordinate matrix $`P_0 = \binom{1\ \zeta_M}{1\ \zeta_M^{-1}} \in M_2(\mathcal{O}_K)`$, we extend `[EMW26, Lemmas 15.8–15.10]` to non-unimodular $`P_0`$ (where $`\operatorname{avg}\log\lvert\det P_0\rvert`$ cancels identically in the Wedge Estimate and lowers the half-root flag cost by $`-\frac{1}{4}\log p`$) and classify every positive cover:

| Cover | Base field $`F`$ ($`f`$) | $`E = \exp(f S_v)`$ | Regime | Role |
| :--- | :--- | :--- | :--- | :--- |
| **$`N = 30`$** | $`\mathbb{Q}(\zeta_{15})^+`$ ($`4`$, PID) | $`4`$ | $`m \ge 2`$ | **Global max of $`A/Y = 0.323950\dots`$** (+58.6% over $`N = 12`$); contains $`\mathbb{Q}(\sqrt{5})`$ |
| **$`N = 24`$** | $`\mathbb{Q}(\sqrt{2}, \sqrt{3})`$ ($`4`$, PID) | $`4`$ | $`m \ge 2`$ | Contains $`\mathbb{Q}(\sqrt{2})`$ & $`\mathbb{Q}(\sqrt{6})`$; Pell & Pell–Lucas ($`A/Y = 0.154938\dots`$) |
| **$`N = 12`$** | $`\mathbb{Q}(\sqrt{3})`$ ($`2`$, PID) | $`2`$ | $`m \ge 2`$ | Global max of $`A/R = 0.042763\dots`$ (`[EMW26]`, Papers I–II); repunits & $`y^2 - 3x^2 = 1`$ |
| **$`N = 5`$** | $`\mathbb{Q}(\sqrt{5})`$ ($`2`$, PID) | $`2 \cdot 5^{-1/4}`$ | $`m \ge 3`$ | **Unique min-$`N`$ cover at $`m \in \{3, 4\}`$**; zero bad-prime loss at $`p = 2, 3`$ |
| **$`N = 3`$** | $`\mathbb{Q}`$ ($`1`$, PID) | $`(4/3)^{1/4}`$ | $`m \ge 5`$ | **Unique min-$`N`$ cover for $`m \ge 5`$** (hexagonal $`A_2`$ lattice); zero loss at $`p = 2`$ |

At $`m = 2`$ (powerful targets), **only** $`M = N \in \{12, 24, 30, 42\}`$ achieve $`A/R > 0`$ across all even $`M \ge 4`$ (proved analytically via $`\varphi(M) \ge \sqrt{M/2}`$ for $`M \ge 10{,}000`$ and exhaustively checked below $`10{,}000`$).

---

## Main Results (Conditional on `[EMW26, Theorem 3.5]`)

### Pillar I — $`N = 30`$ over $`\mathbb{Q}(\zeta_{15})^+`$
- **Powerful Fibonacci & Lucas numbers (Corollary 3.3):** $`F_n`$ ($`n \ge 1`$) is powerful **iff** $`n \in \{1, 2, 6, 12\}`$ (cutoff $`n \le 498`$), and $`L_n`$ ($`n \ge 1`$) is powerful **iff** $`n \in \{1, 3\}`$ (cutoff $`n \le 492`$), upgrading Bugeaud–Mignotte–Siksek (2006) from perfect powers to all powerful numbers.
- **Infinitely many non-Wall–Sun–Sun primes (Corollary 3.5):** $`\ge 0.6731\log X - O(1)`$ via $`F_r, L_r`$ De Koninck–Doyon counting and $`\ge (1.667 - o(1))\log X`$ via pointwise primitive-order counting.
- **Sharpened non-Wieferich primes & arithmetic progressions (Corollary 3.6):**
  - Uniform all-$`X`$, all-$`a \ge 2`$ bound: $`M_a(X) > 0.32395\,\frac{\log X}{\log a} - 321`$ ($`2.72\times`$ `[EMW26, Cor. 15.16]`).
  - Pointwise primitive-order bound: $`M_a(X) \ge (0.8025 - o(1))\,\frac{\log X}{\log a}`$ ($`6.74\times`$ `[EMW26]`).
  - **Progressions $`p \equiv 1 \pmod k`$:** $`\gg_k \frac{\log X}{\log a}`$ for every $`k = 2^r k'`$ ($`k'`$ odd) with $`\sum_{q \mid k'} 1/q < \kappa_{30} = 0.323950\dots`$ (all $`2^r`$, all $`2^r q^s`$ with prime $`q \ge 5`$, plus $`55, 65, 77, 1001, \dots`$), removing the $`abc`$ hypothesis from Graves–Murty (2013) and improving $`\frac{\log X}{\log\log X}`$ to $`\log X`$.
- **Quadratic largest-prime-factor growth & Erdős #977 (Corollary 3.7):** $`P^+(2^{2^m} + 1) \ge (0.11227 - o(1))4^m`$, $`P^+(2^p - 1) \ge (0.11227 - o(1))p^2`$, and $`\liminf \frac{\log P(n! \pm 1)}{n\log n} \ge 0.323950\dots`$.

### Pillar II — $`N = 24`$ over $`\mathbb{Q}(\sqrt{2}, \sqrt{3})`$ & $`N = 12`$ over $`\mathbb{Q}(\sqrt{3})`$
- **Powerful Pell & Pell–Lucas numbers (Theorem 4.2):** $`P_n`$ ($`n \ge 1`$) is powerful **iff** $`n \in \{1, 7\}`$ ($`P_1 = 1, P_7 = 169`$, cutoff $`n \le 563`$), $`H_n = Q_n/2`$ is powerful **iff** $`n = 1`$ (cutoff $`n \le 551`$), $`Q_n = 2 H_n`$ is never powerful, and there are $`\ge (0.1757 - o(1))\log X`$ non-Pell–Wieferich primes.
- **Powerful solutions of $`y^2 - 3x^2 = 1`$ (Theorem 4.2(iv)):** $`x_n`$ is powerful **iff** $`n \in \{1, 2\}`$, and $`y_n`$ is never powerful (cutoff $`n \le 110`$).

### Pillar III — $`N = 5`$ Pentagonal Cover over $`\mathbb{Q}(\sqrt{5})`$
- **Uniform Fermat–Catalan bounds (Corollary 5.2):** For coprime $`x, y, z \ge 1`$, $`p, q \ge 5`$, $`r \ge 3`$, every solution of $`x^p + y^q = z^r`$ satisfies $`z^r < 10^{74}`$ ($`< 10^{30}`$ for $`r \ge 4`$, $`< 10^{25}`$ for $`r \ge 5`$); for $`x^p - y^q = z^r`$, $`\max(x^p, y^q, z^4) < 10^{96}`$ ($`r = 4`$) and $`< 10^{25}`$ ($`r \ge 5`$).
- **Generalized Pillai $`\lvert a x^4 - b y^m \rvert = c`$ (Corollary 5.3):** Uniform effective finiteness over all $`m \ge 4`$.
- **Wagstaff numbers (Corollary 5.4):** No Wagstaff number $`W_p = (2^p + 1)/3`$ ($`p`$ odd prime) is ever $`3`$-full (cutoff $`p \le 226`$, certified up to $`p \le 283`$).
- **$`3`$-full $`S`$-unit sums (Corollary 5.5):** Effective finiteness of coprime $`S`$-unit sums $`a + b = c`$ with $`c`$ $`3`$-full.

### Pillar IV — $`N = 3`$ Hexagonal Cover over $`\mathbb{Q}`$
- **Uniform Fermat–Catalan bounds (Corollary 6.2):** For coprime $`x, y, z \ge 1`$, $`p, q \ge 4`$, $`r \ge 5`$, every solution of $`x^p + y^q = z^r`$ satisfies $`z^r < 10^{249}`$ ($`< 10^{71}`$ for $`r \ge 6`$, $`< 10^{49}`$ for $`r \ge 7`$, $`< 10^{35}`$ for $`r \ge 10`$).
- **Higher-power Lebesgue–Nagell & adjacent $`3`$-full / $`5`$-full integers (Corollary 6.3):** Uniform effective finiteness of $`x^r + D_0 = y^p`$ ($`r \ge 5, p \ge 3`$) and of coprime pairs $`A \pm 1 = B`$ with $`A`$ $`3`$-full and $`B`$ $`5`$-full ($`A < 10^{206}`$).

### Decimal Repunits, Uniform Nagell–Ljunggren, and Erdős #137
- **Repunits (Theorem 7.1):** No decimal repunit $`R_n(10) = (10^n - 1)/9`$ ($`n \ge 2`$) is powerful (cutoff $`n \le 34`$), and there are only finitely many pairs $`(b, n)`$ with $`b \ge 2, n \ge 10`$ for which $`R_n(b) = (b^n - 1)/(b - 1)`$ is powerful.
- **Erdős #137 (Theorem 7.3):** Assuming `[EMW26, Theorems 1.1 & 1.2(ii)]`, for every fixed $`k \ge 3`$, $`\prod_{i=1}^k (n + i)`$ is powerful for only finitely many $`n \ge 0`$, with $`n + 2 < \exp(11.882(k - 1) + 82.632)`$; for $`k = 3`$, even $`n`$ is impossible and odd $`n`$ satisfies $`n + 2 < 2^{130.90}`$.

---

## Repository Contents & Reproducibility

```text
paper/
  main.tex                         # Standalone pdfLaTeX (amsart) preprint (inline bibliography)
  references.bib                   # Archival BibTeX bibliography
  anc/
    verify_paper3_bounds.py        # 55-digit Decimal verification of all constants, norms & cutoffs (< 0.5 s)
    verify_sequences.py            # 100% deterministic offline certification of all 7 finite ranges (~5.2 s)
lean/
  CyclotomicHexagonalKummer.lean   # Zero-sorry, zero-warning Lean 4 / Mathlib formalization
  README.md                        # Theorem inventory and compilation instructions
```

### Run All Verification Scripts (Standard Library Only, Offline)

```bash
python3 paper/anc/verify_paper3_bounds.py
python3 paper/anc/verify_sequences.py
```
