# Dense regrouping with nearly linear side length

Put \(q=(8+\log_2 7)/12\) and
\(\gamma=\log_2(1/q)=\log_2(12/(8+\log_2 7))\). I prove that one uniform
finite-alphabet Mathlib TM2 machine computes the smallest prime factor
of every natural number in **2^{O(n / (log2 n)^gamma)}** steps, where
\(n=\operatorname{length}(\mathrm{encodeNat}(N))\). The machine returns
2 and 1 on 0 and 1. The claim is about the smallest-factor computation.

The multiplication network and the crossing decomposition follow the
[Rudich–Rousseau construction at commit 5f5ff8f](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce).
The proof derives those identities and their
costs below. The changes are an explicit top grouping, dense regrouping
with nearly linear side length, and direct lazy evaluation. This refinement uses characteristic three
to shorten the crossing labels, and preserves divisor nonemptiness by
checking a deterministic family of coefficient vectors.

## Dense regrouping lemma

Consider \(g\) vertices with symmetric nonnegative integer edge widths
\(c_{ab}\), \(c_{aa}=0\). Suppose \(c_{ab}\le B\), write
\(P_*=gB\) and \(U_*=\sum_{a,b}c_{ab}\). Let \(K\ge 2^{64}\) be an
integer, set \(u=1+\lfloor\log_2 K\rfloor\), \(\delta=1/u\), and take
\(g=10000K u^4\). There is an assignment of the vertices to \(K\) groups
such that

- every group has size at most \(2g/K\);
- each pair of distinct groups shares at most
  \((U_*+4\delta gP_*)/K^2\) bits, summing the \(c_{ab}\) with \(a\)
  in the first group and \(b\) in the second.

If \(B=0\) a balanced assignment works. Otherwise assign each vertex
independently and uniformly to a group, solely for this existence proof.
The following elementary tail estimate will be used. For the sum \(X\)
of independent variables in \([0,1]\), with mean \(\mu\le\mu_0\) and
\(0<t\le 2\mu_0\), one has
\[
 \Pr[X\ge\mu+t]\le \exp(-t^2/(4\mu_0)).
\]
Indeed by convexity \(e^{sx}\le1+x(e^s-1)\) for \(0\le x\le1\).
Independence and \(1+y\le e^y\) give
\(\mathbb E e^{s(X-\mu)}\le \exp(\mu(e^s-1-s))\).
For \(0\le s\le1\), the series gives \(e^s-1-s\le s^2(e-2)\le s^2\).
Apply Markov's inequality with \(s=t/(2\mu_0)\). Here and below
\(\exp\) denotes the natural exponential.

For group \(A\), the size has mean \(g/K\), so the probability it
exceeds \(2g/K\) is at most \(\exp(-g/(4K))\). Let \(R_A\) be the
sum over its vertices of \(r_a=\sum_b c_{ab}\). Since \(r_a/P_*\le1\),
the scaled sum \(R_A/P_*\) has mean \(U_* /(KP_*)\le g/K\).
The probability of \(R_A>U_*/K+\delta gP_*/K\) is at most
\(\exp(-\delta^2g/(4K))\).

Fix distinct groups \(A,D\) and condition on the complete membership
set of \(A\) satisfying both bounds. For each \(b\) outside \(A\),
the event it belongs to \(D\) is independent of the other such events
and has probability \(1/(K-1)\). The weight
\(w_b=\sum_{a\in A}c_{ab}\) is at most \(2gB/K=2P_*/K\).
For \(Y=\sum_{b\in D} w_b\), the conditional mean is at most
\[
 \frac{R_A}{K-1}\le \frac{U_*}{K^2}
       +\left(\frac{1}{K-1}+\frac{\delta K}{K-1}\right)\frac{gP_*}{K^2}
 \le \frac{U_*}{K^2}+3\delta\frac{gP_*}{K^2}.
\]
Here \(U_*\le gP_*\), \(1/(K-1)\le\delta\), and \(K/(K-1)\le2\).
The conditional mean of \(Y/(2P_*/K)\) is at most
\((1+\delta)g/(2(K-1))\le2g/K\). Apply the tail bound to that scaled
sum with \(t=\delta g/(2K)\) and \(\mu_0=2g/K\). Conditional on the
good membership set, the probability the desired pair bound fails is
at most \(\exp(-\delta^2g/(32K))\). The bound is uniform over the
conditioning sets, so it also bounds the probability the pair fails
and \(A\) satisfies its two bounds.

A union bound over all groups and ordered pairs now gives total failure
probability at most
\((2K+K^2)\exp(-\delta^2g/(32K))<1\).
The strict inequality follows from
\(\delta^2g/(32K)=312.5u^2\) and \(K<2^u\).
To find a grouping it suffices to enumerate \(K^g\) assignments and
test sizes and pair sums. Per assignment there are polynomially many
operations in \(g,K\) and the maximum bit length of a width. The test
can use rational thresholds by integer cross multiplication.
In the algorithm below it can test a known, possibly looser,
upper bound on \(U_*\) in place of \(U_*\).

## Representation of network values

For a network, a vertex \(a\) has a finite state set \(S_a\) and a
weight \(W_a(s)\). An edge \(a<b\) with width \(c_{ab}\) contributes
\(\sum_{\theta\in\{0,1\}^{c_{ab}}} f_{ab}(s_a,\theta) h_{ab}(s_b,\theta)\).
The value is the sum over all states of the product of vertex weights
and edge contributions in a commutative ring. Distribute all the edge
sums first. The equivalent expression has a single bit string for each
unordered edge, which both endpoints use.

Grouping preserves the value in the following representation. For each
pair of groups concatenate one label for each edge between them in
a fixed order, padded with zero bits to any common width \(L\) at
least as large as that pair's concatenated width. The table at a group
on its incident labels is zero on nonzero padding. Otherwise it
sums over the states of its members and the labels of its internal
edges, taking the product of the associated weights and local edge
factors. Summing the product of the tables over all shared labels
recovers the original value by the distributed expression and the
unique padding. Call this a clique of width \(L\). The inputs of each
table can include a dummy all-zero diagonal label. Such tables are
evaluated on request from the sum formulas.

## The multiplication network

For \(N\ge2\), let \(s\) be least with \(n\le 2^{4s+2}\). Put
\(H=2^s\), \(A=2H\), \(b=2H^2=AH\), \(T=A^2=2b\), and \(w=4b+1\).
Then \(H^4=O(n)\) and \(n\le b^2\). Use base \(D=2^b\).
The candidate factors each have \(b\) digits, with leading zeros.
The transform uses length \(T\), zero-padding those digits.
Work for the transform modulo the odd integer \(m_0=2^{4b}+1\)
and put \(\omega=16\bmod m_0\). We have
\(\omega^{T/2}=-1\) and \(\omega^T=1\), and \(T\) is invertible
since \(T\) is a power of two.

For a sequence \(X_0,\ldots,X_{T-1}\), put
\(\widehat X_k=\sum_i X_i\omega^{ik}\) in this modular ring.
For \(k\) not a multiple of \(T\), the powers \(\omega^{ik}\)
sum to zero. Indeed if \(k\bmod T=2^v e\) with \(e\) odd, the
shift by \(T/2^{v+1}\) multiplies the summand by \(-1\).
Partition the \(T\) indices into consecutive blocks of twice
that shift and pair the two halves of each block. For a multiple
of \(T\), the sum is \(T\). This proves inversion by the
transform with \(\omega^{-1}\) followed by multiplication by
\(T^{-1}\), by expanding the two sums. Expanding the product
of two forward transforms therefore gives the cyclic
convolution of the digit sequences on inversion. The first
\(b\) slots are the only possible nonzero digits, so
there is no cyclic wrap in their convolution. Each ordinary
coefficient is at most \(b(D-1)^2<2^{4b}+1\), since
\(b\le2^b\). Thus its canonical modular representative is the
ordinary nonnegative coefficient.

Here is the decomposition into small gates. For input index
\(i=r+A i'\) and transform index \(k=k_1+A k_2\), all the
radix-\(A\) indices run from 0 to \(A-1\). Define
\[
 F_{r,k_1}(X)=\omega^{rk_1}
        \sum_{i'=0}^{A-1}X_{r+Ai'}\omega^{Ai'k_1}.
\]
Then
\[
 \widehat X_{k_1+A k_2}
       =\sum_{r=0}^{A-1}F_{r,k_1}(X)\omega^{Ar k_2}.
\]
The identity follows by expanding the right side and using
\(\omega^{A^2}=1\) for the missing exponent term \(A^2i'k_2\).
Use the same two-stage formula with \(\omega^{-1}\) for inversion.

- In each of two factor layers, vertex \(r\) holds the
  first \(H\) digits at indices \(r+A i'\) of its sequence.
  Later digits are fixed zero. It sends \(F_{r,k_1}\) to each
  vertex \(k_1\) of the middle layer. The weight of the first
  factor's vertex checks the bits of its digits at positions
  \(\ge k\) against the corresponding bits of \(x\) shifted by
  \(k\). Reject separately if \(x\ge2^{b^2-k}\).
  For our queries \(0\le k\le n\), this enforces exactly
  \(\lfloor d/2^k\rfloor=x\) for the first factor \(d\).
- Middle vertex \(k_1\) holds the \(2A\) purported messages
  from the two factor layers. For each \(k_2\) it can
  compute the corresponding two forward transforms with
  the second-stage formula and multiply them. It uses the
  inverse root and first-stage formula with layer index
  \(k_1\) to send the result \(I_{k_1,j_1}\) to each vertex
  \(j_1\) of the inverse layer. Explicitly, if \(B_{k_2}\)
  is the product for \(k_1+A k_2\), the message is
  \(\omega^{-k_1 j_1}\sum_{k_2}B_{k_2}\omega^{-A k_2 j_1}\).
- Inverse vertex \(j_1\) holds the \(A\) messages from the
  middle vertices and sends the modular coefficient
  \(T^{-1}\sum_{k_1}I_{k_1,j_1}\omega^{-A k_1 j_2}\) to
  carry vertex \(j=j_1+A j_2\), for every \(j_2\).
- Carry vertex \(j\) holds the purported coefficient \(z_j\),
  represented in \([0,m_0)\), and carry-in \(c_j\) of \(w\) bits.
  Its weight checks that \((z_j+c_j)\bmod D\) is digit \(j\) of \(N\),
  with \(c_0=0\) and \(\lfloor(z_{T-1}+c_{T-1})/D\rfloor=0\)
  imposed at the ends. It sends
  \(\lfloor(z_j+c_j)/D\rfloor\) to the next carry vertex.
  This fits in \(w\) bits since \(z_j,c_j<2^w\) and \(D\ge2\).

Every message link enforces equality between the sender's computed
message and the receiving state's corresponding component.
Implement it by the product of their two equality tests with
a common label of \(w\) bits, summed over that label. There is
exactly one successful label when the messages agree.
All vertex weights are their indicated checks, or one when no
check is specified. The complete network is over the desired
outer ring, while the transform computations performed within
its local functions use the separate modulus \(m_0\).

For any two fixed digit strings, equality of messages determines
every middle and inverse state and all the carry states uniquely,
in layer and carry order. The convolution and carry equations
enforce that the product equals \(N\). For the forward direction,
multiply \(z_j+c_j=D c_{j+1}+\text{digit}_j(N)\) by \(D^j\)
and sum, using both zero end carries. Conversely if the product
is \(N\), ordinary carry propagation produces its digits over
the \(T\) slots and zero last carry, since the product is
less than \(D^T\). Both factors are nonzero because \(N\ge2\).
There is one successful pair of strings for each divisor \(d\) of
\(N\) having the indicated prefix, since its unique cofactor is
\(N/d\) and both fit in \(b^2\) bits. Thus the network value is
the image in the outer ring of the exact number of such divisors.

A vertex in any of the first four layers uses \(O(Aw)\) state
bits, and a carry vertex uses \(O(w)\). Invalid binary encodings
of a residue are skipped in state enumerations. Every local
function above is polynomial time for a fixed state and label.
The transforms use at most a fixed nesting of loops of length
\(A\) on \(O(w)\)-bit residues, and powers are computed by
squaring on exponents of polynomial bit length. Compute
\(T^{-1}\) as the appropriate power of \((m_0+1)/2\) modulo
\(m_0\) and use \(\omega^{-1}=\omega^{T-1}\). Extract digits
and test prefixes with shifts and bit scans. This also bounds
costs on arbitrary states whose messages are inconsistent.

## Prefix nonemptiness in characteristic three

For an integer \(m\ge1\), let
\(\mathcal R_m=\mathbb F_3[X]/(X^m-1)\). A residue has a unique
coefficient vector of length \(m\), because the modulus is monic.
Addition is coordinatewise and multiplication is cyclic convolution,
which takes \(O(m^2)\) field operations by the elementary method.
Thus operations use polynomial bit time in \(m+1\) on tapes.
The working ring of each outer network will be \(\mathcal R_m\).
The Fourier transforms inside its multiplication gates still
use their separate modulus \(m_0\).

For a prefix query, let \(S\) be the set of divisors with that
prefix. We can distinguish an empty \(S\) by finding a nonzero
\(\sum_{d\in S}X^{d\bmod m}\) in one of a controlled number of
rings \(\mathcal R_m\). For \(n\ge2\), define the integer
\[
 b_n=\lceil\sqrt n\rceil\lceil\log_2(n+1)\rceil+
          \left\lceil\frac{2n}{\lfloor\log_2 n\rfloor}\right\rceil,
 \qquad D_n=2^{b_n}.
\]
Every positive integer \(a<2^n\) has at most \(D_n\) divisors.
For primes at most \(\sqrt n\), there are at most
\(\lceil\sqrt n\rceil\) distinct primes and at most \(n+1\)
exponent choices for each. For primes greater than \(\sqrt n\),
their total multiplicity in \(a\) is at most
\(2n/\lfloor\log_2 n\rfloor\), by taking logarithms of their
product. For multiplicity \(v\), the divisor choice factor
\(v+1\) is at most \(2^v\). Multiplying these bounds gives \(D_n\).
Also \(b_n=O(n/\log_2 n)\).

If \(S\ne\varnothing\), at least one \(m\) in
\(\{1,\dots,D_n^3+1\}\) gives distinct residues for all \(d\in S\).
In fact each distinct pair rules out only the positive divisors
of \(|d-d'|<2^n\). The total number of excluded moduli is at most
\(\binom{|S|}{2}D_n<D_n^3+1\).
For a modulus with distinct residues, the vector has a coefficient
one at each represented residue, so is nonzero. For an empty
\(S\) it is zero for every modulus. Testing this range of moduli
in order thus decides prefix nonemptiness. No randomness or
search for field generators is involved.

To produce the vector, give the first factor vertex \(r\) an
additional weight \(X^e\), where \(e\) is the integer contribution
of its digits to \(d\), reduced modulo \(m\). All first-factor
vertices together contribute \(X^{d\bmod m}\). Each \(e\)
is obtained by modular powering of the known digit base and
adding the appropriate contributions for the positions \(r+Ai'\).
The equality and carry conditions proved above are unchanged.
There is one successful assignment per divisor with the prefix,
so the network value is exactly the required coefficient vector.

## Reducing a grid clique to line networks

The construction below supplies the identities and local cost of
the three-bit crossing decomposition used at every depth. Regard
three-bit strings as vectors over \(\mathbb F_2\).
For two such vectors set
\[
 \phi(p,q)=\sum_{i\le j}p_iq_j+q_1p_2p_3+p_1q_2p_3+p_1p_2q_3,
 \qquad \sigma(p,q)=(-1)^{\phi(p,q)}.
\]
Define \(\psi_h(p,q)=[p+q=h]\sigma(p,q)\) for the eight labels \(h\).
For the two diagonal equalities in a rectangle, write \(x,y\)
for the two strings held in its first row and \(u,v\) for those
in its second, in column order. The equalities are \(x=v\) and
\(y=u\). For one block put
\[
 R=\sum_h\psi_h(x,y)\psi_h(v,u),\qquad
 C=\sum_h\psi_h(x,u)\psi_h(v,y).
\]
Then \(R+C=2[x=v][y=u]\). To prove this, if \(x+y+u+v\ne0\)
both sums vanish and the equalities cannot both hold. Otherwise
put \(k=x+v=y+u\). If \(k=0\) each sum is one, since its
unique nonzero term is the square of a sign. For \(k\ne0\),
the exponents of the two signs in \(R,C\) add modulo two to
\(\phi(x,y)+\phi(x+k,y+k)+\phi(x,y+k)+\phi(x+k,y)\).
The bilinear part contributes \(\sum_{i\le j}k_i k_j\).
For example the \(q_1p_2p_3\) term contributes
\(k_1(k_2p_3+k_3p_2+k_2k_3)\). The other two cubic terms
are its cyclic versions. Their linear-in-\(p\) terms cancel
and their constant sum is \(k_1k_2k_3\).
The resulting exponent sum is therefore
\(1+\prod_{i=1}^3(1+k_i)=1\) for \(k\ne0\).
The signs cancel, proving the identity over the integers
and hence over every commutative ring.

The expensive factorization can be compressed in characteristic
three. To see this on the row partition, index each side by a
pair, using \((x,y)\) and \((v,u)\). The xor of the pair is a
block index \(k\) with 8 values. Across different blocks the
functions vanish. In block \(k\), index the pair by its first
coordinate \(j\in\{0,\ldots,7\}\), and write \(s_j\) for its
sign \(\sigma(j,j+k)\) with three-bit addition in the argument.
The cheap row matrix \(R\) is \(ss^\top\). The proven crossing
identity makes the expensive row matrix \(C=2I-ss^\top\).
Since \(s^\top s=8\) and the characteristic is three,
\(C s=(2-8)s=0\). The last coordinate \(s_7\) is a unit.
Hence the last column of \(C\) is a linear combination of
the first seven with coefficients \(-s_j/s_7\), \(0\le j<7\).
An explicit factor label is now \((k,j)\) with 56 choices.
The first factor is zero unless the row's block is \(k\)
and otherwise gives its entry of column \(j\).
The second is zero unless the column's block is \(k\)
and otherwise equals \([j=h]-[h=7]s_j/s_7\) for that
column index \(h\). Summing gives \(C\) on that block.
In the column partition use pairs \((x,u)\) and \((v,y)\).
Then \(C\) is cheap and \(R=2I-ss^\top\) has the same
compression. All evaluations use constant-size operations
on the given bits and on elements of the prime field,
embedded into \(\mathcal R_m\).

For strings of length \(\lambda\), pad each to
\(t=\lceil\lambda/3\rceil\) blocks of three bits.
For a rectangle let \(A_i\) be the coefficient of \(Z^i\)
in \(\prod_{s=1}^t(R_s+Z C_s)\). The sum of the coefficients
is \(2^t\) times the equality indicators for the whole strings.
In the row partition, encode the subset of \(i\) selected
\(C\) blocks by a \(t\)-bit mask. For a valid mask, the remaining
label encodes a mixed-radix string with 8 choices per cheap
block and 56 choices per expensive block. This uses
\(\lceil\log_2(8^{t-i}56^i)\rceil\) bits.
Both sides can decode the same mask and integer label by
successive divisions, and define their factors as zero on invalid
encodings. Their product sums over exactly the selected-block
expansion of the coefficient. In the column partition interchange
\(i\) and \(t-i\) in this width. Alternatively either partition
can encode the entire pair of strings on one side in \(2\lambda\)
bits and have the other side compute the coefficient.
Take the smaller width in each partition, giving \(c_{\rm row}\)
and \(c_{\rm col}\). Both are at most \(2\lambda\). Their sum satisfies
\[
 c_{\rm row}+c_{\rm col}
  \le 5t+\lceil\log_2(56^t)\rceil+1=:F(t).
\]
Indeed the two masks cost \(2t\); the cheap label widths
sum to \(3t\); and \(\lceil x\rceil+\lceil y\rceil\le
\lceil x+y\rceil+1\) accounts for the two expensive label widths.
All lengths are exact binary computations on \(O(t+1)\) bits.
The integer \(\lceil\log_2 h\rceil\) of a positive \(h\)
is the bit length of \(h-1\), with length zero at \(h=1\).

For the mask-based factorization, one factor evaluation scans
the bits and evaluates one constant-size primitive per block.
For the trivial factorization, one function tests equality and
the other computes the coefficient with a list of length at most
\(t+1\) by multiplying the \(t\) linear factors in sequence.
This takes \(O((t+1)^2)\) ring additions and multiplications.
Both implementations take polynomial bit time in \(n+m\)
for the widths used below.

For a clique on \(g^2\) vertices of width \(\lambda\), arrange
its vertices in a \(g\)-by-\(g\) grid. Expand its value with
each vertex carrying its own copy of every incident string
and testing equality with the other endpoint's copy.
Equality restores the single-label expression for its value.
Include the diagonal-zero checks. Between points of
different rows and columns the two diagonal equalities of
one unique rectangle account for each such pair exactly
once. Replace their product by the sum of the \(A_i\) terms,
with the common multiplier \(2^t\) per rectangle. By
distributivity, \(2^{tR}\) times the clique value is a sum
of \((t+1)^R\) terms, with \(R=\binom g2^2\), indexed by
one coefficient choice per rectangle.

For each such choice, collect the vertex states in each
row as one line state of \(g^3\lambda\) bits. Its weight
evaluates the \(g\) original clique tables and checks the
diagonal bits and straight equalities within the row.
Each pair of rows now has a product of \(g\) straight
equalities in the columns and one rectangle coefficient
per pair of columns. Concatenate their rank labels using
the row factorization above, for total width
\(g\lambda+\sum_{\text{column pairs}} c_{\rm row}\).
This represents exactly the choice's contribution as a
network value. Collecting by columns with the column
factorization gives the same contribution. Each line
network's edge width is at most
\(g\lambda+2\lambda\binom g2=g^2\lambda\).
Its total width uses ordered pairs. The smaller of the
two totals is at most their average. An exact upper bound is
\[
 \widehat U(g,\lambda)
   =2\binom g2 g\lambda+\binom g2^2 F(t)
   \le g^3\lambda+qg^4\lambda+3g^4.
\]
In fact \(F(t)\le (5+\log_2 56)t+2\) and
\(t\le(\lambda+2)/3\), with \(5+\log_2 56<11\) and
\(q=(5+\log_2 56)/12\). The exact integer \(\widehat U\)
is computable without evaluating real logarithms.
The choice indices and \(\lambda\) determine the width
matrices and which orientation to use.

## Parameters and top clique

Define \(K_0=2^{64}\), \(u(K)=1+\lfloor\log_2 K\rfloor\),
\(g(K)=10000K u(K)^4\) and \(K_{d+1}=g(K_d)^2\).
For \(n\ge K_0^{40}\), choose the greatest \(\ell\) with
\(K_\ell^{40}\le n\) and let \(P=K_\ell\). For shorter
inputs use direct trial division with the conventions
for 0 and 1. For \(N\ge2\) in that range test integers from 2 to \(N\)
in order until the remainder is zero. The finite cutoff costs a
fixed amount in an eventual asymptotic bound. Compute \(\ell\) by iterating the
recurrence and comparing the next \(40\)th power to \(n\),
with binary arithmetic. For \(K\ge2^{64}\) one has
\(10000u(K)^4\le K\), since it holds at \(u=65\) with
\(K\ge2^{u-1}\) and \(2^{u-1}/u^4\) increases for \(u\ge65\).
Consequently \(K_{d+1}\le K_d^4\), and testing the first
unsuccessful threshold also uses polynomially many bits.

Group the multiplication network directly into \(P\) groups.
For the first four layers assign vertex \(i\) to
\(\lfloor iP/A\rfloor\). For carry vertex \(j=j_1+A j_2\)
assign it to \(\lfloor j_2P/A\rfloor\). Each group contains
at most \(M_A=\lceil A/P\rceil\) vertices in each short layer
and at most \(A M_A\) carry vertices. For any two distinct
groups, among the complete bipartite links between two
factor layers and the middle, and between middle and
inverse, the number between the groups is at most \(6M_A^2\).
There are three complete bipartite layer pairs, and each
contributes at most \(M_A^2\) in either direction between
the groups. For inverse-to-carry links there are at most
\(2M_A^2\) edges between the groups: in one direction each
of the at most \(M_A\) inverse indices \(j_1\) connects to
at most \(M_A\) carry vertices with eligible \(j_2\).
Along the chain of carry vertices the group assignment
is nondecreasing in \(j\), so at most one neighboring
carry-pair edge joins any fixed pair of distinct groups.
Every link uses \(w\) bits. Take uniform top width
\[
 L_\ell=(8M_A^2+1)w .
\]
The clique construction from grouping gives the
weighted multiplication network's value. Its layout is computable
in polynomial time without inspecting table entries.

Every short-layer vertex shares at most \(3A w\) bits
with all neighbors, and a carry vertex at most \(3w\).
Consequently the total of state and incident edge bits
in one group is \(O(AM_Aw)\), including every internal
edge label that a table must enumerate. This is
\(O(n/P+n^{3/4})\), using \(A=O(n^{1/4})\),
\(w=O(n^{1/2})\) and \(M_A\le A/P+1\).
One top table evaluation therefore costs
\(2^{O(n/P+n^{3/4})}\operatorname{poly}(n+m)\), including
local work polynomial in \(n+m\) per term. The initial width
measure \(N_\ell=P^2L_\ell\) is \(O(n+P^2n^{1/2})=O(n)\)
because \(P\le n^{1/40}\). All quantities used to create
or query this clique are uniform functions of the input.

## Descending clique computation

Given a clique with \(K_{d+1}=g_d^2\) vertices and width
\(\lambda=L_{d+1}\), where \(g_d=g(K_d)\), enumerate the rectangle
choices of the preceding grid expansion. For each choice compute both width matrices
from the indices, take the orientation of smaller total, and
regroup the \(g_d\) lines into \(K_d\) groups using the dense lemma.
Use the same threshold for all choices at this depth:
\[
 L_d=\left\lfloor
 \frac{u_d\widehat U(g_d,\lambda)+4g_d^4\lambda}{u_d K_d^2}
 \right\rfloor,\qquad u_d=u(K_d).
\]
The lemma applies with \(B=g_d^2\lambda\) and \(P_*=g_d^3\lambda\).
The selected total is at most \(\widehat U(g_d,\lambda)\), so
the pair-width bound of the lemma is at most the argument
of the floor. The integer pair width is therefore at most \(L_d\).
The resulting clique represents the chosen orientation's value.
The table at any group sums over at most \(2g_d/K_d\) line states,
each of \(g_d^3\lambda\) bits, and over the internal edge labels.
The latter total at most \((2g_d/K_d)g_d^3\lambda\), using the
row-sum upper bound. Thus at most \(4g_d^4\lambda/K_d\) bits
are enumerated for this table. Each term calls at most
\((2g_d/K_d)g_d\) parent clique tables, and takes
additional bit time polynomial in \(n+m\) for the ring operations
and edge factors. The grouping itself depends only on the
width matrices and is computed once per child descriptor.

Represent a child descriptor by its parent descriptor, its
choice indices, its orientation and grouping, and its width.
All \(L_d\) are fixed in advance by the recurrence. The tree
of descriptors can be explored depth first. At the bottom,
compute a clique's value by enumerating the \(\binom{K_0}2 L_0\)
bits of the shared pair labels. Evaluate the product of its
tables for each assignment, with zero diagonal labels, and sum.
Use a single accumulator to sum the values over all paths.
Store only the active descriptors and partial sums.

For each modulus \(m\) in the prefix test the recursion computes
\(2^a\) times the weighted multiplication network's value, with
\[
 a=\sum_{d=0}^{\ell-1}\lceil L_{d+1}/3\rceil\binom{g_d}2^2,
\]
by the exact identities at each level in \(\mathcal R_m\).
The scalar is common to all branches because all widths are
fixed at each depth. The element \(2\in\mathbb F_3\) is a unit,
so the sum of leaves is zero exactly when the network value is
zero. Test the resulting coefficient vector directly for zero.

## Uniform cost at all lengths

Let \(N_d=K_d^2L_d\). The recurrence gives
\[
 N_d\le a_d N_{d+1}+3g_d^4,
 \qquad a_d=q+1/g_d+4/u_d.
\]
Each \(a_d\le99/100\) since \(q<11/12\),
\(u_d\ge65\) and \(g_d\ge K_d\ge2^{64}\).
Also \(K_{d+1}\ge K_d^2\) and \(u_d\ge64\cdot 2^d\).
Thus the sum over \(d\ge0\) of the corrections \(1/g_d+4/u_d\)
is finite. Using \(1+x\le e^x\) on \(a_d/q\), any product
from depth \(d\) through depth \(r-1\) is at most \(C_0q^{r-d}\)
with a single absolute \(C_0\). Since \(g_d\le P^2\) for
\(d<\ell\), the additive terms are bounded using a geometric
sum with ratio \(99/100\). For all \(0\le d\le\ell\) this yields
\[
 N_d=O(nq^{\ell-d}+P^8).
\]
The constants here are uniform in depth. In particular \(N_d=O(n)\)
and all the widths, counters and dimensions in one descriptor
are polynomial in \(n\). The coefficient vectors have \(m\)
field entries, and \(m\le D_n^3+1=2^{O(n/\log_2 n)}\).
All ring operations can use time and storage polynomial in \(n+m\).

For a global operation count, the logarithm of the number
of recursion paths is at most
\(\sum_{d<\ell}\binom{g_d}2^2\log_2(\lceil L_{d+1}/3\rceil+1)
 =O(\ell P^8\log(n+2))\).
There are at most \((\ell+1)\) times as many descriptor nodes
as paths. At each step the grouping cost per child is
\(K_d^{g_d}\operatorname{poly}(n+m)\).
One may bound the maximum of these costs by their product,
whose logarithm is \(O(\ell P^2\log(n+2))\).
Below the grouping choices, the logarithm of the cost to evaluate
one bottom table is at most
\[
 O\!\left((1+\ell)\log(n+m+2)+\sum_{d=0}^{\ell-1}N_{d+1}/K_d
                      +n/P+n^{3/4}\right).
\]
Indeed the local table cost multiplies the parent table upper bound
by at most \(2^{O(N_{d+1}/K_d)}\operatorname{poly}(n+m)\) for each depth.
The evaluation of a bottom clique value adds \(O(N_0+\log(n+m+2))\)
to the logarithmic cost for shared labels and its table product.
Because \(K_d\ge K_0 2^d\) and \(1/(2q)<1\),
\[
 \sum_{d<\ell}N_{d+1}/K_d
     =O\!\left(nq^\ell\sum_{d<\ell}(2q)^{-d}
                   +P^8\sum_{d<\ell}2^{-d}\right)
     =O(nq^\ell+P^8).
\]
In particular successive table recomputations have a summable
exponent cost through the repeated charges.

It remains to express the depth in terms of \(n\). For
\(x_d=\log_2 K_d\), the recurrence reads
\[
 x_{d+1}=2x_d+2\log_2(10000)+8\log_2 u_d.
\]
Since \(64\cdot2^d\le x_d\le 64\cdot4^d\), the last two terms
are \(O(d+1)\). Dividing by \(2^{d+1}\) and summing increments
shows that \(x_d=\Theta(2^d)\). Across every full threshold
interval \(P^{40}\le n<K_{\ell+1}^{40}\) we therefore have
\(\log_2 n=\Theta(2^\ell)\) and
\(q^\ell=\Theta((\log_2 n)^{-\gamma})\).
We have both \(P\le n^{1/40}\) and \(n<P^{160}\).
Thus \(n/P=O(n^{1-1/160})\),
and \(P^8\le n^{1/5}\). These powers and \(n^{3/4}\), even multiplied by
the polylogarithmic terms for depth and search, are
\(o(nq^\ell)\). The top grouping itself takes polynomial time.
The contribution of \((1+\ell)\log(n+m+2)\) is
\(O(n\log\log n/\log n)\), also \(o(nq^\ell)\) since
\(0<\gamma<1\) from \(1/2<q<1\). This counts the polynomial work in \(m\)
even when it is charged at every depth. The logarithm of
the number of tested moduli is \(O(n/\log_2 n)\).
The full cost of a prefix nonemptiness query is therefore
\(2^{O(nq^\ell)}\).

For \(N\ge2\), check \(r=2,3,\ldots,n\) in order using the queries
with \(k=r-1,x=1\), to locate the first bit length with a divisor
of that length. Then extend the prefix by 0 whenever the
corresponding next-prefix set is nonempty, and by 1 otherwise.
A divisor exists by the choice of \(r\), and this obtains the
minimum divisor greater than 1. That divisor is prime,
since any proper factor would be a smaller divisor of \(N\).
At most \(2n\) prefix queries and polynomial extra bit work suffice.

## Simulation in the required model

The algorithm can run on a fixed finite-alphabet multitape Turing
machine with polynomial overhead in \(n+m\) per enumerated work item.
Records are binary strings separated by delimiters, and counters,
labels, group maps, coefficient tables, running products, and
recursion frames are stored as strings on its work tapes.
At any point the number of active descriptor and table frames
is \(O(1+\ell)\). Each uses space polynomial in \(n+m\). The enumerations
can keep their current counters, products and partial sums
without storing their completed terms. The bit counts above
are at most polynomial in \(n+m\) per frame, so indexing any recorded
array by sequential tape scans, with binary counters, takes
overhead polynomial in \(n+m\) per access. Implement the arithmetic by
the binary school methods and modular exponentiation by
squaring. The descriptions of the routines call only a
fixed finite collection of loops and subroutines, with
dynamic indices and depths stored on tape. All choices are
enumerated deterministically using a fixed ordering.

To implement a tape on Mathlib TM2, reserve one stack for each
side of its head and keep the head symbol in finite control.
On a head move, push to the opposite side the symbol written
in the old cell, and pop the new head symbol from the side
toward which the head moves. An empty pop supplies the blank
symbol; past either stack boundary the corresponding tape
cells represent blanks. A transition reads a fixed number
of head symbols in control, performs fixed finite push/pop
actions, updates the control, and jumps to the next label.
Induction on simulated steps gives the tape configuration
invariant. Each transition uses a bounded number of TM2 steps
by the `push`, `pop`, `load`, `branch` and `goto` statements
of `TM2.Stmt`. The number of tapes and local symbol types
are fixed, so all stack alphabets, labels and internal states
are finite. The Bool input stack can be popped in order into
the tape representation with \(O(n)\) work. Mathlib
`encodeNat` uses little-endian bits and zero is empty.
The Boolean output stack is filled by scanning the binary result
from most significant to least significant so its top reads
the least significant bit. This costs polynomial time within
the bound. Before halting, pop every stack other than the
output stack through its empty marker, then use a final
`load` followed by `halt` to set the control to its initial state.
Cleanup costs at most a constant times the simulated time plus
input length, since each current stack entry was present initially
or was pushed by a simulated transition. This produces exactly
the configuration `FinTM2.haltList` with the output list.

This constructs a fixed `FinTM2` with input and output alphabets
Bool. The simulation and preceding correctness argument give
`TM2OutputsInTime` for each input with a common length function.
For example one may take the maximum of the halting times over
all naturals of each encoding length, with value zero for an
empty class. It satisfies the uniform eventual upper bound,
and so constructs `TM2ComputableInTime encodeNat encodeNat Nat.minFac`
with finite stack alphabets. The tape overhead was included in the
polynomial factors in \(n+m\), with logarithmic cost absorbed above.

## Declared bound and rational envelope

The machine has \(T_M(n)\le 2^{C n/(\log_2 n)^\gamma}\)
for one real \(C>0\) and all integers \(n\ge n_0\ge2\).
The constant and threshold are independent of the input
and its length. Since \(7^{16}<2^{45}\),
\(q<(8+45/16)/12=173/192\). Also \(192^{20}>8\cdot173^{20}\).
It follows that \(\gamma>3/20\). For any fixed \(C\)
in the guarantee, eventually
\(C/(\log_2 n)^{\gamma-3/20}\le1\), so
\(T_M(n)=O(2^{n/(\log_2 n)^{3/20}})\) with coefficient one.
Its exponential-rate projection is zero, and the coarse
\(O(2^n)\) bound follows.
