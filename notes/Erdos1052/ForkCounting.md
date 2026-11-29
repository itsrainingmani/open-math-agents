# Which branches can be charged to the fixed core in Erdős #1052?

Fix a positive odd integer \(c\). Vary the positive exponent \(a\) and the finite set \(S\) of primes coprime to \(2^a c\). A completion means that \(n=2^a c\prod_{p\in S}p\) satisfies the unitary-perfect balance \(\sigma^*(n)=2n\). In the catalogue fork targets the odd core is also powerful. Write \(\Omega(c)\) for its number of prime factors counted with multiplicity. Every bound below on the number of branches is independent of \(a\), \(S\), and the sizes of their primes.

## A fixed-core bound for collisions

Follow an edge from \(x\) to any odd prime divisor of \(x+1\). Call a subtree colliding if some descendant \(v\) has an odd factor pair \(u w\mid v+1\) whose two subtrees reach a common prime. This includes the repeated child \(u=w\). The collision test uses all arithmetic descendants, even those outside \(S\). A marked support edge has a child smaller than a sibling.

* In any antichain of marked support edges, at most \(\Omega(c)\) smaller children have colliding subtrees. An antichain here means that the child of one edge cannot reach the parent of another along support edges. [Lean theorem `colliding_marked_edges`](ForkForest.lean#L862)
* Allow nesting and retain marks whose smaller child and at least one larger sibling each have colliding subtrees. The number of these marks **plus** the number of colliding support roots is at most \(\Omega(c)\). A support root has no parent in \(S\). [Lean theorem `global_colliding_siblings`](ForkForest.lean#L922)

The proof assigns disjoint parts of the multiplicative balance to incomparable descendants. If one part pays out only a power of two, its odd primes must all occur in that part's simple support. A collision would require two copies of a prime. Each colliding part therefore consumes at least one prime occurrence in \(c\). A count of children in the resulting forest extends the argument to nested marks when both sibling subtrees collide.

The catalogue reduction splits the remaining antichain into smaller children whose complete arithmetic descent is a chain and those whose descent has distinct children without a collision. If these two families have bounds \(B_1(c)\) and \(B_2(c)\), the whole antichain has bound \(B_1(c)+B_2(c)+\Omega(c)\). [Exact reduction and converse](https://github.com/lefttosolve2/open-math-agents/pull/79186)

## A family the charge misses

The primes \(P=227540557\) and \(Q=272695050493\) give two disjoint trees. Their shifts factor as

\[
 P+1=2\cdot7\cdot31\cdot524287,\qquad Q+1=2\cdot127\cdot8191\cdot131071.
\]

All six leaves are distinct Mersenne primes. Put \(M=P^2Q^2\cdot7\cdot31\cdot524287\cdot127\cdot8191\cdot131071\). For every \(j\geq0\),

\[
\gcd(2^{2585382641974906398+j\varphi(M)}+1,M)=PQ.
\]

Both roots therefore occur exactly once in the same binary source and none of the six leaves occurs there. Four children have a larger sibling. On the eight-vertex support, multiplying the source factor \(PQ\) by the shifts pays exactly \(2^{66}\) times the product of the support. These are local divisibility configurations for infinitely many exponents. Existence of a completion at any of those exponents is open here. More generally any finite set of primes congruent to 5 modulo 8 divides a common \(2^a+1\) for infinitely many \(a\). [Primality, congruence, and tree certificates](SimultaneousStars.lean)

The full balance still detects an arithmetic cost for this particular pair. The respective orders of 2 are 75,846,852 and 90,898,350,164. Their coprime odd parts are \(3^2\cdot2106857\) and \(31\cdot733051211\). If both roots divide the binary source of any actual completion, then \(\Omega(c)\geq5\). This applies even when the core is only assumed odd. Proving a uniform charge requires controlling reuse of these order factors across different roots. [Exact orders](TernaryOrders.lean) · [Five-factor lower bound](StarFloorOnly.lean)

A smaller example has one branch extending two edges. The roots 619 and 1777 both divide \(2^{11433t}+1\) for every odd \(t\). The first splits at 5 and 31, with 5 leading to 3. The second splits at 7 and 127. The unrestricted trees share no descendant, and the seven-vertex support gives the exact dyadic multiplier \(2^{21}\). [Lean witness](ForkForest.lean#L1007)

To bound the remaining antichain, one needs a bound depending only on \(c\) for the number of nonmaximal children with collision-free descent. The path estimate below forces a second large prime at the binary source or at an earlier fork for sufficiently large Mersenne children. Bounding how many children can use the same witness would advance the proof. [Path reduction](https://github.com/lefttosolve2/open-math-agents/pull/78628)

## Exponents and the number of possible orders

Let \(m\) be the odd part of a completed exponent \(a\) and \(k=\Omega(c)\). Then \(\tau(m)\leq\max(2^k,2k+2)\), where \(\tau\) counts positive divisors. Each prime divisor of \(2^a+1\) has multiplicative order equal to twice a divisor of \(a\) with the same 2-adic valuation as \(a\). Thus this controls the number of possible orders in each completion. The number of roots sharing an order remains open. The earlier fixed-core notes derive qualitative boundedness in §6, equation (12). [Explicit bound](FixedCoreFinal.lean#L2864) · [Earlier argument](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L335-L405) · [Catalogue proof](https://github.com/lefttosolve2/open-math-agents/pull/78121)

If each member of a finite branch family can be assigned an odd prime divisor of \(a\), and each label is used at most \(t\) times, then the family has at most \(t\max(1,\Omega(c))\) members. An odd prime divisor of a binary root's multiplicative order gives such a label. This leaves two tasks for that approach, proving a core-dependent bound on reuse and handling roots whose order is a power of two. [Finite-fibre bound](PrimeLabelMultiplicity.lean)

For the fixed-core catalogue step with \(c\) powerful, discard \(a<\max(5,c)\). Given a completion, only one lower exponent can witness nonminimality under proper odd-quotient descent. It is \(a/p\) with \(p\) the unique odd prime dividing \(a\), \(p^2\mid a\), and \(a/p\) above the cutoff. It has a completion exactly when the two exponents have the same excess \(h(2^x+1)-x\) for Defant's additive height \(h\). For the normalized balance with denominator 81 and dyadic parameter 7, the distinct exponents 9, 11, 13, 15, 16, 17, and 19 are all minimal. Their seven explicit supports show that a one-to-one charge of normalized minimal bases to the four prime occurrences in 81 fails. [Fixed-core equivalence](FixedCorePlateau.lean#L2008) · [Normalized witness](StrippedWitness.lean#L29) · [Catalogue reduction](https://github.com/lefttosolve2/open-math-agents/pull/78561)

The multiplicative formula for \(\sigma^*\) goes back to Subbarao and Warren. Maciejewski keeps the binary source explicit in bounded enumerations and identifies an unresolved prime-index case. Defant constructs the additive height used in the exponent argument. [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4) · [Maciejewski](https://arxiv.org/abs/2605.20475) · [Defant](https://arxiv.org/abs/1501.00971)

The Lean sources use the project's pinned Lean 4.33.1 and Mathlib, together with the merged reduction modules named in each source. To replay the short modules, first compile `FixedCoreFinal.lean` and `TernaryOrders.lean` to their same-named `.olean` files with the note directory on `LEAN_PATH`. The audited declarations use `propext`, `Classical.choice`, and `Quot.sound`.
