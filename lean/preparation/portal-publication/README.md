# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ordowski’s question on odd integers and powers of two

## Original statement

    Does there exist an odd positive integer $n$ such that $a(n)>1$ and
    $$
    n\equiv a(n)\pmod{\operatorname{ord}_{n}(2)}?
    $$
    For such an $n$, the latter congruence is equivalent to
    $$
    2^n\equiv 2^{a(n)}\pmod n.
    $$

## Source or original work

    Thomas Ordowski posed this as the third question in his December 2, 2019 comment on OEIS A051903. On September 30, 2026, Ansh Mishra reported an affirmative answer in the same entry and cited his joint paper with Aryan Senthilkumar.

## Definitions and assumptions

    For a positive integer $n$, write $v_p(n)$ for the exponent of a prime $p$ in its factorization. Define $a(n)=\max_{p\mid n}v_p(n)$, where the maximum ranges over the distinct prime divisors of $n$, and set $a(1)=0$. For odd $n$, the class of $2$ is a unit modulo $n$. Write $\operatorname{ord}_{n}(2)$ for its multiplicative order.
