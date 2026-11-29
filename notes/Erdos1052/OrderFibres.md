# Forks whose binary roots have the same order of 2

Fix an odd integer $c>0$. A completion consists of a binary exponent $a>0$ and a finite set $S$ of simple primes coprime to $2^a c$ such that $2^a c\prod_{p\in S}p$ is unitary perfect. A support edge $p\to r$ means $r\mid p+1$ with $p,r\in S$. Write $\Omega(c)$ for the number of prime factors of $c$ counted with multiplicity.

## What can be discarded from a single order class

Let $2d$ divide $2a$ but not $a$, and let $R$ be the primes of $S$ at which 2 has exact multiplicative order $2d$. For every integer $B\ge0$ there are subsets $G\subseteq R$ and $T\subseteq S$ with all of the following properties.

* At most $\Omega(c)+2(B+1)$ roots of $R$ are outside $G$.
* Every $q\in T$ exceeds $B$ and satisfies $(B+1)v_2(q+1)<d+1$.
* With $P=\prod_{p\in G}p$, the exact identity $P\prod_{q\in T}(q+1)=2^{\lceil\log_2 P\rceil}\prod_{q\in T}q$ holds. Thus every retained root belongs to $T$, and every odd prime dividing a shift in $T$ also belongs to $T$.

To see the dependence on $d$, separate $Q=\prod_{p\in R}p$ from the full seed. It divides both $2^a+1$ and $2^d+1$. Allocate its shifts on a subset $U$ of the support. The payout is $M=Q\prod_{q\in U}(1+1/q)<2Q$, since the full simple-prime product is below 2. Hence $\sum_{q\in U}v_2(q+1)\le\lceil\log_2 Q\rceil\le d+1$. At most $B+1$ vertices spend at least $(d+1)/(B+1)$. Each source root whose allocated subtree meets one of these vertices or a small prime can be discarded once. The remaining subtrees with odd payout consume disjoint prime occurrences of $c$. [Lean declarations](SameOrderWindow.lean)

If $y=\max(0,|R|-\Omega(c))$, then $y^2\le d$. When $y>0$ the sharper inequality $y^2+1\le\lceil\log_2 Q\rceil$ holds. Each unit of $y$ requires a different Mersenne terminal in the allocated support. Its exponent is prime and costs that many two-adic valuations. The sum of $y$ distinct primes is at least $y^2+1$. [Exact theorem](ExactOrderPacking.lean)

This leaves the size of a pure packet $G$ in which every vertex is above the fixed cutoff and every individual two-adic valuation is small relative to the order. The estimate allows $d$ and the primes in $G$ to vary with $a$.

## Which branch labels have bounded multiplicity

Suppose a family of marked edges is incomparable in the support tree. If each smaller child reaches a Mersenne prime dividing $2^a-1$, its prime exponent divides $a$. Distinct branches obtain distinct terminal exponents. The number of branches is at most $\max(1,\Omega(c))+\mathbf 1_{2\mid a}$. [Lean theorem](MersenneTerminals.lean)

More generally an internal prime $z$ is eligible when its order $e$ is odd, $e\mid a$, and $2^e-1\le z^k$, for a fixed positive integer $k$. Each order has at most $k$ such primes, since their product divides $2^e-1$. Combined with the fixed-core divisor count, this bounds an incomparable family reaching eligible vertices by $k\max(2^{\Omega(c)},2\Omega(c)+2)$. The nested version counts marks where both a smaller child and a larger sibling reach eligible vertices. [Internal vertices](MinusLayers.lean) · [Nested marks](NestedSlots.lean)

For an arbitrary family of marked edges, continue from each smaller child by always taking the largest support child. These paths are disjoint even for nested marks. A path encountering an odd core factor in a shift consumes one residual core occurrence. Every other path ends at its own Mersenne prime. If $N_L$ counts distinct such reachable Mersenne endpoints of exponent greater than $L$, then $N_L\le |A|\le N_L+\pi(L)+B_c$, where $B_c$ is the sum over $q\mid c$ of $v_q(c)-v_q(\sigma^*(c))-v_q(2^a+1)$, with natural subtraction. Thus $B_c\le\Omega(c)$. [Largest-child paths and endpoint counts](ForkRoutes.lean)

A clean fork can miss all those minus-layer labels. The prime 1777 has the two Mersenne children 7 and 127. For $a=37+j\varphi(1777^2\cdot7\cdot127)$ the root occurs simply in $2^a+1$, neither child occurs there, and all three vertices are coprime to $2^a-1$. Their local payout is exactly $2^{11}$. The witness has no asserted unitary-perfect completion. [Infinite progression and exact identity](MinusEscape.lean)

## An exact order collision

The only primes at which 2 has order 60 are 61 and 1321. Their complete odd-shift trees are disjoint. The first runs from 61 to 31. The second runs from 1321 through 661, 331 and 83 to 3 and 7. Both roots occur exactly once in the same binary seed for an infinite arithmetic progression of exponents, with every proper descendant absent from that seed. The eight-vertex product pays exactly $2^{17}$. Only the second tree forks. For an actual completion with powerful core and $a$ an odd multiple of 30, the full seed and the paths to 7 force $c\ge8575$ and $\Omega(c)\ge8$. [Complete order classification, progression, and core divisors](OrderSixty.lean)

The merged same-order parent gives a factorial estimate at $d$ and a terminal-exponent estimate at $a$. Its support allocation and the earlier fixed-core exponent bounds supply the starting point for these results. Subbarao and Warren give the unitary divisor formula. Maciejewski treats bounded source configurations and leaves the prime-index cyclotomic case open. [Merged parent](https://github.com/lefttosolve2/open-math-agents/blob/7972856edc/reductions/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R4.lean) · [Original paper](https://doi.org/10.4153/CMB-1966-018-4) · [Bounded-box analysis](https://arxiv.org/abs/2605.20475)

The sources use the pinned Lean 4.33.1 and the merged reduction library. For the small modules, place this note directory on LEAN_PATH and compile SameOrderWindow before ExactOrderPacking. For the order labels, compile FixedCoreFinal, PrimeLabelMultiplicity, MersenneTerminals, MinusLayers and then NestedSlots or MinusEscape in that order.
