# Local laws for Pascal rows and a prime cutoff of Erdős

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Paper, 12 pages](paper/pascal-row-laws.pdf) · [LaTeX](paper/pascal-row-laws.tex) · [Lean declarations](RowLaws.lean) · [Axiom report](verification/lean.txt)

## How far up the primes do we need to go?

Take a large row of Pascal’s triangle. For each binomial coefficient, multiply in its prime-power factors in order of increasing prime. Stop as soon as the product exceeds the square of the row number. This is the cutoff $B(n,k)$ asked about by [Erdős in 1979, p. 77](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=7).

For $n$ uniform in $[X,2X)$ and a uniform column of that row, the limiting probabilities are **one half at 7 and one half at 11**. There is a second effect. The fraction of a row stopping at 7 varies substantially from row to row, with limiting distribution $\Phi(Z/\sqrt{2})$ for a standard normal $Z$. Here $\Phi$ is the standard normal distribution function. Theorems 1 and 10 give the result and its extension to prefixes. Theorem 7 gives a simultaneous local limit theorem at any fixed finite list of primes.

These are results of the **written proof**. The different worst-case question in [Erdős problem 684](https://www.erdosproblems.com/684) remains open.

## A normalization checked in Lean

[Spiegelhofer and Wallner, arXiv:1710.10884v1, Theorem 2.1, p. 3](https://arxiv.org/pdf/1710.10884v1#page=3) give a normal approximation for the power of 2 dividing a binomial coefficient. With $L=\lfloor\log_2 n\rfloor$, their displayed preprint formula uses standard deviation $\sqrt L$. For a single fixed positive tolerance, **all** $2^L$ rows in every dyadic block from $L=50$ are exceptions to that formula. This statement concerns the linked preprint version. The typeset journal theorem has not been inspected.

Lean also verifies the following positive results about the second moment around $L-s_2(n)$, with $s_2$ the binary digit sum.

- The typical second moment divided by $L$ tends to $1/2$. For any $\delta>0$ the exceptional fraction at tolerance $\delta$ is at most $26/(\delta^2 L)$.
- The largest second moment in the block is between $2L/3-9/2$ and $2L/3+15/4$.
- The paper goes further and proves the normal approximation at the **corrected scale** $\sqrt{L/2}$ with an exponentially small fraction of exceptions. The normal approximation at the corrected scale is a written theorem.

## Reproduction

The project pins Lean and Mathlib 4.36.0. The Python runs use only the standard library.

```sh
lake exe cache get
lake --wfail build
lake env lean RowLaws.lean
python3 -B check_moments.py
python3 -B check_prefix.py
```

All 13 printed dependencies use only `propext`, `Classical.choice`, and `Quot.sound`. The top-level file prints the exact asymptotic statement that is negated.

| File | Scope |
|---|---|
| [Kernel](RowLaws/Kernel.lean) | Exact pair sums for nested periods |
| [Moment](RowLaws/Moment.lean) | Binary binomial valuations, centering and the uniform obstruction |
| [Comparison](RowLaws/Comparison.lean) | Error at most 7/2 relative to the digit sum in equation (2) |
| [Typical](RowLaws/Typical.lean) and [Witness](RowLaws/Witness.lean) | Sharp leading coefficient 2/3 and concentration at 1/2 |
| [Normal](RowLaws/Normal.lean) and [RowLaws](RowLaws.lean) | Separation from the standard normal and negation of the preprint formula |
| [Moment checks](verification/rows.txt) and [prefix checks](verification/prefix.txt) | Finite checks independent of the proofs |

[Input hashes](verification/sha256.txt) · [License](LICENSE)

[GitHub Actions](https://github.com/IulianRobert94/pascal-row-laws/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/pascal-row-laws) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
