# Scope and priority record

Iulian Robert Andrei · 26 December 2026 · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/pascal-row-laws)

## Original statements

- [Spiegelhofer and Wallner, 30 October 2017, arXiv:1710.10884v1](https://arxiv.org/pdf/1710.10884v1#page=3). Equations (1.2) and (1.3) count valuations and the first lines of section 2 define the floor extension and standard Gaussian. Theorem 2.1 uses a threshold $L-s_2(n)+u$, divides the count by $n+1$ and evaluates the standard normal distribution function at $u/\sqrt L$. Its tolerance comparison is non-strict. The code defines the same event, including zero and the endpoint columns, for lower-inclusive, upper-exclusive dyadic blocks. [RowLaws.lean](RowLaws.lean) defines `preprint21`, proves `all_exceptions` and negates `preprint21`. The upper endpoint of each block is excluded.
- The [arXiv version record](https://arxiv.org/abs/1710.10884) and the [journal DOI](https://doi.org/10.1016/j.jnt.2018.04.010) were distinguished. Only the arXiv formula was checked against the proof. A change in the journal version, a separate correction or earlier observations by others remain possible.
- [Erdős, Some unconventional problems in number theory, 1979, pp. 76–77](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=7). The cutoff $B(n,k)$ uses full powers of primes through the cutoff and a strict crossing of $n^2$. The new manuscript treats typical rows and prefixes. The least column $A(n)$ and its worst-case growth in [problem 684](https://www.erdosproblems.com/684) are different.

## Literature reviewed

The search included the title and identifier of the 2017 preprint with variants of “correction”, “erratum”, “variance”, “normalization”, “Pascal rows” and “local limit”, the two authors’ publication lists, and combinations of binomial valuations, Kummer borrows, several bases, normal approximation and the 1979 cutoff. The search covered web and arXiv records and public GitHub code.

- [Rowland, A matrix generalization of a theorem of Fine](https://arxiv.org/abs/1704.05872) gives the matrix framework for row generating polynomials. Kummer’s theorem, the matrix approach, and the general connection to digit sums are established.
- [Spiegelhofer and Wallner, The binary digits of n+t](https://arxiv.org/abs/2005.07167) prove Gaussian approximation for digit-sum differences when adding a fixed integer in the natural-density model. The row problem conditions on the final state.
- [Drmota and Spiegelhofer](https://arxiv.org/abs/2501.00850) and [Müllner and Shubin](https://arxiv.org/abs/2612.39654) study joint digit sums of a sampled integer. The problem in section 5 involves simultaneous valuations at a fixed sum $k+(n-k)=n$ and a variable prefix.
- [Li, Erdős Problem 684 at Density One](https://arxiv.org/abs/2606.08216) studies the least column and Gaussian fluctuations with a prescribed column, varying the row. Here the prime set is fixed, with variation inside each row and between rows.

I did not locate a prior correction of the exact displayed preprint scale or a prior statement of the joint row law and the two-prime transition as formulated in the paper. These are bounded search findings. They do not establish priority over all previous literature or private work. No peer review is implied. OpenAI Codex assisted as a research and verification tool.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/pascal-row-laws/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/pascal-row-laws/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
