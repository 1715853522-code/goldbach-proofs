# 小偶数覆盖第四批 / Finite-range coverage IV

令 $X(a)=\exp(\exp a)$。以下各题将偶数写成一个素数加一个至少为 2 的整数，余项的素因子按重数计。[RFC1](../../../../RFC1-小偶数上的Goldbach.md)

Write $X(a)=\exp(\exp a)$. Each statement represents an even integer as a prime plus an integer at least 2, whose prime factors are counted with multiplicity. [RFC1](../../../../RFC1-小偶数上的Goldbach.md)

## Prototype ranges

**FR-10001.** 每个偶数 $4\le n<X(5)$ 都有余项至多含 14 个素因子的表示。当 $n<X(19/5)$ 时，同一个素数对应的余项至多有 4 个素因子。这两档界改进了 FR-8005 的 $14,47$ 和 FR-9006 的 $10,33$。[Lean 命题](tasks/L-goldbach-finite-rough-four-fourteen.json)

**FR-10001.** Every even $4\le n<X(5)$ has a representation whose remainder has at most 14 prime factors. When $n<X(19/5)$, the same prime gives a remainder with at most 4 prime factors. These bounds sharpen the pairs $14,47$ in FR-8005 and $10,33$ in FR-9006. [Lean statement](tasks/L-goldbach-finite-rough-four-fourteen.json)

## RFC1.1 range

**FR-10002.** 每个偶数 $4\le n\le10^{316}$ 都有余项至多含 58 个素因子的表示，范围包含 RFC1.1 的切点。[Lean 命题](tasks/L-goldbach-finite-rough-58-to-316.json)

**FR-10002.** Every even $4\le n\le10^{316}$ has a representation whose remainder has at most 58 prime factors. The range includes the RFC1.1 cutoff. [Lean statement](tasks/L-goldbach-finite-rough-58-to-316.json)

## Extended range

**FR-10003.** 对每个偶数 $4\le n\le10^{1303}$，存在余项至多有 229 个素因子的表示。[Lean 命题](tasks/L-goldbach-finite-rough-229-to-1303.json)

**FR-10003.** Every even $4\le n\le10^{1303}$ has a representation whose remainder has at most 229 prime factors. [Lean statement](tasks/L-goldbach-finite-rough-229-to-1303.json)

三条命题均已有完整的 Lean 4 证明。

Complete Lean 4 proofs are available for all three statements.
