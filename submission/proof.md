# Explicit half-logarithmic deterministic factoring bound

One fixed finite-alphabet Mathlib TM2 computes \(\mathrm{Nat.minFac}\)
on all natural inputs in **O(2^(440*n/sqrt(log2 n)))** steps.
Here \(n=\operatorname{length}(\mathrm{encodeNat}(N))\), the logarithm
is base two, and the eventual bound applies to \(n\ge2\). On 0 and 1
the conventional outputs are 2 and 1.

The multiplication network uses length-bounded factors, a rectangular
two-stage Fourier transform and blocked carry propagation. The contraction is the Cauchy and tapered
Hermite method, specialized below to the needed scalar ring and input
graph with explicit constants. Begin by implementing the convention
on 0 and 1. For \(N\ge2\), compute requested divisor-prefix counts by the
following uniform algorithm.

## Prefix queries and the compact rectangular network

For \(N\ge2\), a query specifies \(r\), the bit length of a
candidate divisor \(d\), and the condition
\(\lfloor d/2^k\rfloor=x\), for \(2\le r\le n\) and \(0\le k<r\).
Every such divisor has \(2^{r-1}\le d<2^r\). Its cofactor
\(e=N/d\) satisfies \(e<2^{n-r+1}\) since \(N<2^n\).
These two width bounds together allow an ordinary convolution
whose total input length is at most \(n+1\) before digit rounding.

For \(n\ge16\), let \(T\) be the least power of two with
\(T^{100}\ge n^{99}\) and set \(b=\lceil(n+1)/(T-1)\rceil\).
Use digit base \(D=2^b\). Take
\[
 d_1=\lceil r/b\rceil,\qquad d_2=\lceil(n-r+1)/b\rceil .
\]
The first and second factors have at most \(d_1\) and \(d_2\)
digits respectively, and each is extended with zero digits to
length \(T\). Indeed \(d_1+d_2\le\lceil(n+1)/b\rceil+1\le T\),
using \(\lceil s\rceil+\lceil t\rceil\le\lceil s+t\rceil+1\).
The routines can use direct trial division for \(n<16\).
A query with \(x\ge2^{r-k}\) immediately has count zero.

Write \(T=AC\) with \(A=2^{\lceil(\log_2 T)/2\rceil}\)
and \(C=2^{\lfloor(\log_2 T)/2\rfloor}\), both at least 2.
Use the classical unconditional Linnik theorem in its uniform form:
there are absolute \(C_1,L_1\) such that for every \(q\ge2\) and
each reduced residue class modulo \(q\), its least prime is at
most \(C_1 q^{L_1}\). Apply it with \(q=T\) and the class 1.
Enumerate \(p=1+jT\) for \(j\ge1\) and use trial division to
find its first prime. This costs polynomial time in \(n\)
since \(T\le n^{O(1)}\); the search needs no value of \(C_1,L_1\).
[Standard uniform form of Linnik's theorem](https://www.impan.pl/shop/en/publication/transaction/download/product/83078)

Let \(e_*\) be least with \(p^{e_*}>T(D-1)^2\) and set
\(m_0=p^{e_*}\). Find a primitive \(T\)-th root \(\omega_1\)
modulo \(p\) by trying \(g\in\{1,\ldots,p-1\}\) and testing
\(g^{(p-1)/T}\) for a half power of \(-1\).
The multiplicative group of a finite field is cyclic, so
such a \(g\) exists. One proof of cyclicity is that an
abelian group of field units has an element whose order is
the least common multiple of all its element orders, by
taking products of their prime-power components. If that
order were less than the group size, the corresponding
polynomial \(X^m-1\) would have more than \(m\) roots.
Here \(T\) is a power of two dividing \(p-1\), so the half-power
test ensures exact order \(T\).

Lift the solution of \(X^T-1=0\) from \(p\) to \(p^{e_*}\).
If \(g_j\) is a root modulo \(p^j\), its next lift is
\(g_j+c p^j\), where the linear congruence
\[
 (g_j^T-1)/p^j+T g_j^{T-1}c\equiv0\pmod p
\]
has unique \(c\) modulo \(p\) because the derivative is a
unit. Compute the quotient modulo \(p\) from a modular
power at precision \(p^{j+1}\). This is a polynomial-time
procedure using binary arithmetic. The final root \(\omega\)
satisfies \(\omega^T=1\) and \(\omega^{T/2}=-1\) modulo
\(m_0\). Indeed the latter half power has square one and
is \(-1\) modulo \(p\). The two factors of \(h^2-1\)
cannot both be divisible by the odd prime \(p\), so
\(h+1\) is divisible by \(p^{e_*}\).
Let \(w\) be the bit length of \(m_0-1\), sufficient to
hold every canonical residue. Since \(p\le T^{O(1)}\)
and \(e_*\) is minimal, \(w=2b+O(\log n)\) for large \(n\).
All modular search, lifting and arithmetic use polynomial
bit time and finite tapes.

The transform
of \(X=(X_0,\ldots,X_{T-1})\) is
\(\widehat X_j=\sum_i X_i\omega^{ij}\).
To prove inversion, for \(j\) nonzero modulo \(T\) take \(v\)
to be the valuation of \(j\bmod T\) and shift by
\(T/2^{v+1}\), which negates \(\omega^{ij}\).
Pair indices in halves of consecutive blocks of twice the shift.
This gives sum zero, while at \(j=0\) modulo \(T\) the sum
is \(T\). Thus the inverse uses \(\omega^{-1}\) and the
inverse of \(T\), which exists in the odd-modulus ring.
Expanding the product of two transforms and applying this
inverse gives their cyclic convolution. There is no wrap,
since the two supported lengths sum to at most \(T\).
The ordinary coefficients are at most \(T(D-1)^2<m_0\),
so their canonical representatives are the ordinary integers.

For input index \(i=a+A s\), with \(a<A,s<C\), and
frequency \(k'=k_1+C k_2\), with \(k_1<C,k_2<A\), put
\[
 F_{a,k_1}(X)=\omega^{a k_1}
      \sum_{s=0}^{C-1}X_{a+A s}\omega^{A s k_1},
 \qquad
 \widehat X_{k_1+C k_2}
     =\sum_{a=0}^{A-1}F_{a,k_1}(X)\omega^{C a k_2}.
\]
The cross term \(AC s k_2\) vanishes in the exponent, proving
the formula. For the inverse, use the opposite radix order
because the inverse input index is \(k_1+C k_2\).
A message is a shared bit string on edges, with one Boolean
edge per bit. Canonical residue ranges are tested at vertices.
No private state bits are introduced. Use the following predicates.

- Each of two factor layers has \(A\) vertices. Vertex \(a\)
  reads its \(C\) words \(F_{a,k_1}\) on edges to the middle
  layer, removes the twist \(\omega^{a k_1}\), and inverts
  the length-\(C\) transform with root \(\omega^A\).
  The same pairing argument applies, since
  \((\omega^A)^{C/2}=-1\) and \(C\) is invertible.
  It recovers the unique list of digits at positions \(a+A s\).
  Check the digits are below \(D\) in range and zero outside
  the factor's allowed digit count. The first factor also
  checks its bits above position \(r-1\) are zero, its bit
  at \(r-1\) is one, and its bits at positions \(k\) and
  above equal those of \(x\) shifted by \(k\).
  The second checks its bits at positions \(n-r+1\) and
  above are zero. These checks enforce the actual bit
  lengths even in a partially occupied leading digit.
- Middle vertex \(k_1\) reads the two sets of \(A\) words,
  computes the two second-stage transforms, and their
  pointwise product \(J_{k_2}\) for \(0\le k_2<A\).
  Its word to inverse vertex \(j_1<A\) must equal
  \[
    I_{k_1,j_1}=\omega^{-k_1j_1}
               \sum_{k_2=0}^{A-1}J_{k_2}\omega^{-C k_2j_1}.
  \]
- Inverse vertex \(j_1\) reads all \(C\) middle words.
  For \(j_2<C\) its coefficient word at index \(j=j_1+A j_2\)
  must equal the second inverse stage
  \[
    z_j=T^{-1}\sum_{k_1=0}^{C-1}I_{k_1,j_1}\omega^{-A k_1j_2}.
  \]
- Partition \(0,\ldots,T-1\) into consecutive blocks of at
  most \(J=\lceil T^{1/3}\rceil\) indices. Each block is
  one carry vertex. It reads the coefficients at its indices
  and the carry at the beginning of the block. Within the
  block compute the recurrence
  \(z_j+c_j=N_j+D c_{j+1}\), where \(N_j\) is digit \(j\) of
  \(N\); in implementation check the remainder and propagate
  the quotient. The carry at the next boundary is checked
  against the appropriate shared word. Use \(w_c=b+\log_2T\)
  bits for each boundary carry. At the two ends impose
  \(c_0=c_T=0\). In a true multiplication
  \(c_j\le T(D-1)\) follows by induction from
  \(z_j\le T(D-1)^2\), so every carry fits below \(TD=2^{w_c}\).
  On arbitrary incident bits a check also rejects a boundary
  carry that cannot be represented in the allotted width.

Local computations are polynomial in \(n\). In particular,
the transforms have polynomially many terms on \(O(w)\)-bit
residues and can use modular exponentiation by squaring.
Use \(\omega^{-1}=\omega^{T-1}\) and powers of \((m_0+1)/2\)
for inverses of powers of two. Boundaries and digit positions
use ordinary binary arithmetic and sequential scans.

For every satisfying assignment, the two factor words give
one pair of positive factors with the required bit lengths
and prefix. This follows from the inverse transform and the
carry equations multiplied by \(D^j\) and summed using zero
end carries. In the other direction, a divisor of the required
length has a unique cofactor of the allowed length. It
determines all factor words, middle and inverse words, and
carry boundary words uniquely. Its ordinary carry propagation
satisfies the checks since there is no convolution wrap and
the true product is \(N<D^T\). Thus the Boolean contraction
counts exactly the specified divisors.

## Boolean edge count and bipartition

Place the two factor layers and the inverse layer on the left,
and the middle layer and all carry blocks on the right.
Subdivide the carry-boundary edges by distinct equality vertices,
whose introduction has one unique extension of each carry
bit. All other links already join opposite sides. There are
\(T\) words of width \(w\) in each of the three complete
layer pairs and one coefficient word for each of \(T\) slots.
The number of Boolean edges is therefore
\[
 M_0=4Tw+2(\lceil T/J\rceil-1)w_c .
\]
Here \(T=\Theta(n^{99/100})\), \(Tb=n+O(n/T+T)\)
and \(b=\Theta(n^{1/100})\).
Thus \(w=2b+O(\log n)=2b+o(b)\) and \(w_c=b+O(\log_2 T)\).
It follows that \(M_0=(8+o(1))n\) and eventually
\(M_0\le (801/100)n\).
The degrees of the transform vertices are
\(O((A+C)w)=O(n^{101/200})\). Carry blocks have degree
\(O(Jw+w_c)=O(n^{17/50})\), and equality vertices have
degree two. There is at most one coefficient word between
any one inverse vertex and one carry block because successive
coefficients from that inverse vertex are spaced \(A\)
positions apart and \(J\le A\). Thus the maximum Boolean
edge multiplicity is \(O(w)\), including all other pairs.
The graph and its port order take polynomial bit time
to construct.

## Bipartite contraction at the half-logarithmic rate

The following is the binary, scalar-coefficient specialization of
the Cauchy and tapered Hermite contraction method in Appendix D of
the [OpenAI preprint, revised 25 October 2026](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf).
The argument below supplies the contraction proof and numerical
estimates for this application. The use of a linear-size Boolean
network with this contraction method for factoring is also in
[Shunia's factoring preprint](https://hexagonmath.org/pdf/2610.00711v1).
The gate analysis above and the TM2 implementation below give the
specific size and model accounting used here.

Take \(\lambda=\lceil\log_2 n\rceil\) for \(n\ge2\). The input
network will have \(M_0\le (801/100)n\), maximum degree at most
\(\Delta=\lceil n^{51/100}\rceil\) eventually, and Boolean
predicates. We use precision \(p_0=M_0+1\), so the answer
in \(\mathbb Z/2^{p_0}\mathbb Z\) represents the integer count
without wrap. During the computation the entries may belong to
larger coefficient rings and may use greater precision.

**Arithmetic.** Set \(e=4\lambda\), and find a monic degree-\(e\)
polynomial \(f\) with binary coefficients below its leading term,
irreducible modulo 2. Enumerate candidates and test division
by all monic polynomials of degrees 1 through \(\lfloor e/2\rfloor\)
over \(\mathbb F_2\). The costs are polynomial in \(n\).
For existence, the roots of \(Z^{2^e}-Z\) in a splitting field
are distinct and form a field of size \(2^e\). An element of
degree less than \(e\) generates a subfield of degree a proper
divisor of \(e\), hence at most \(\lfloor e/2\rfloor\).
For each such degree \(j\) all these elements satisfy
\(Z^{2^j}-Z=0\), so their union has fewer than \(2^e\) elements.
An element of full degree gives the required irreducible polynomial.

Let \(K=\mathbb Q[U]/(f)\) and
\(\mathcal O=\mathbb Z_{(2)}[U]/(f)\), where \(\mathbb Z_{(2)}\)
consists of rationals with odd denominator. The reduction of
\(\mathcal O\) modulo 2 is a field by construction. Also \(f\)
is irreducible over \(\mathbb Q\) by monicity and Gauss's lemma.
Arithmetic in \(\mathcal O/(2^p)\) uses \(e\) binary residues
of \(p\) bits in the basis \(1,U,\ldots,U^{e-1}\).
An element nonzero modulo 2 is invertible in this quotient:
invert modulo 2 by polynomial Euclid and lift by
\(v\mapsto v(2-av)\) for the element \(a\). Its error squares
at each step. This uses polynomial bit time in \(e,p\).
For interpolation, use the \(2^e\) lifts with binary
coordinates. Distinct lifts have invertible difference.

A tensor entry supplied modulo \(2^p\) is lifted into
\(\mathcal O\) by using its canonical integer coordinates.
A tensor is tagged with its creation precision. Any later
call evaluates its entry at that original precision and
uses the very same integer coordinates at the larger
precision. This fixes the entrywise lifts before each
deformation. The lift is a choice of representatives and
the algorithm uses no homomorphism from low precision to
high precision.

**Recursion parameters.** Put
\(H_*=\lceil n/\lfloor\sqrt\lambda\rfloor\rceil\),
\(r=64\), and \(\epsilon=69/1000\).
Let \(\mu=\lceil n^{77/1000}\rceil\) bound the multiplicity
between any two vertices. This holds at the root for large
\(n\) because each pair of adjacent nonsubdivided vertices
shares at most one message of \(O(n^{1/100})\) bits.
A call with \(M\le H_*\) edges evaluates directly.
At active depth \(d\) choose
\[
 u=u_d=\left\lfloor\epsilon\lambda/10^d\right\rfloor,\qquad
 a=a_d=\sum_{j=0}^d(u_j+\sigma),\qquad
 \sigma=8\lceil\log_2(\lambda+1)\rceil,\qquad
 L=2^a,\quad R=r^a,\quad E=R^2 .
\]
Write \(a_{-1}=0\). The child graph below has at most \(M/31\)
edges, degree at most \(\Delta\) and multiplicity at most
\(\mu\). Thus on active paths \(H_*<M\le(801/100)n\,31^{-d}\)
and \(d\le (\log_2\lambda)/(2\log_2 31)+O(1)\).
The inequality \(10^5<31^4\) implies \(u\ge\lambda^{3/5}\)
eventually, uniformly at these depths. Also \(u\le M\).
Since \(a\le (10/9)\epsilon\lambda+O((\log\lambda)^2)\),
one has eventually
\[
 L\le n^{48/625},\qquad R\le n^{288/625},\qquad
 LE=o(H_*),\qquad 2L\le\min(\Delta,\mu).
\]
Here \((10/9)\epsilon=23/300<48/625\) and
\(6(10/9)\epsilon=23/50<288/625\).
The algorithm checks the needed integer conditions at each step
and contracts directly upon failure. In particular check \(4\le
u\le a\), \(u\le M\), the input degree and multiplicity, the
bound on \(2L\), and interpolation capacity. The packing tests
are given next. For large enough \(n\) all tests pass at every
active call, by the estimates and the child invariants below.
All parameters use integer arithmetic, including the computation
of \(\Delta\) by comparing 100th powers with \(n^{51}\).

**Balanced packets.** We use a deterministic two-step allocation
of vertex word labels. The following bounded-weight allocation
argument supplies both existence and an efficient algorithm.

For one constraint on the sum \(X\) of weights assigned to a
particular uniformly chosen class with probability \(1/R\),
let each individual weight be an integer from 0 to \(W\) with
\(W\ge1\), and assume \(\mathbb E X\le U\). Take rational
\(0<\eta\le1\), set \(\xi=1+\eta/(4W)\), and let
\(K=\lceil(1+\eta)U\rceil\). Use the potential \(\xi^{X-K}\).
By independence and convexity,
\(\mathbb E \xi^X\le\exp((U/W)(\xi^W-1))\).
In detail, the expected factor for weight \(w\) is
\(1+(\xi^w-1)/R\), with
\(\xi^w-1\le(w/W)(\xi^W-1)\).
Let \(t=W\ln\xi\), so \(\eta/8\le t\le\eta/4\).
Using \(e^t-1\le t+t^2\) gives
\[
 \ln\mathbb E\xi^{X-K}
 \le (U/W)(-(1+\eta)t+e^t-1)
 \le -3\eta^2 U/(32W).
\]
This uses no computation of real-valued potentials. The actual
powers and conditional expectations are rational. For any finite
list of constraints on the same independent class assignments,
if the sum of expected potentials is less than one, fix the
assignments sequentially by minimizing the conditional sum.
At each step try all \(R\) words. For a constraint multiply
the powers from fixed assignments and the expected factors
from the remaining independent assignments. The average over
the possible next words is the current conditional value, so
the minimum cannot increase it. At termination all constraints
have \(X<K\), since any \(X\ge K\) would give a term of at least
one. The final inequality implies \(X\le(1+\eta)U\).
The whole calculation is polynomial in \(n\) when the graph,
\(R\), weights, constraint counts and \(K\) are polynomially
bounded. For example \(\xi^{w}\) has polynomial bit length
for polynomial w, as do products of polynomially many such
rational factors; exact sums over the constraints preserve
polynomial bit length. The initial sum can be checked exactly.
If it is not below one, use direct contraction instead.

For the first allocation assign words to the left vertices.
For every word \(\alpha\) require the sum of their incident
degrees in class \(\alpha\) to be at most
\((1001/1000)M/R\). Use the preceding estimate with
\(W=\Delta,\ U=M/R,\ \eta=1/1000\).
For each right vertex \(b\) and left class \(\alpha\),
the variable \(Y_{b,\alpha}\) is the number of edges
from \(b\) to that class. Its mean is bounded by \(\Delta/R\)
and each contributing weight is at most \(\mu\).
Use \(W=\mu,\ U=\Delta/R+256\lambda\mu,\ \eta=1\).
This allows \(Y_{b,\alpha}\le 2\Delta/R+512\lambda\mu\).
The ratio \(M/(R\Delta)\) for the first kind of constraint
grows by a positive power of \(n\), since
\(288/625+51/100<1\). For the second kind
\(U/W\ge256\lambda\), so its bound on expected
potential is at most \(e^{-24\lambda}\).
There are \(O(n)\) vertices per active call:
the root has no isolated vertices and \(O(n)\) edges,
and the total number of vertices added along a path is
bounded by twice the sum of the edge counts along that
path. Thus there are \(O(nR)\) constraints. The sum of
expected potentials is below one for all sufficiently
large \(n\), uniformly on active calls.

For the second allocation fix the left words just chosen and
assign right words. For each pair \((\alpha,\beta)\), take
weight \(Y_{b,\alpha}\) on right vertex \(b\) and constrain
the sum in right class \(\beta\).
Use \(W=\lceil 2\Delta/R+512\lambda\mu\rceil\),
\(U=(1001/1000)M/E\), and \(\eta=1/1000\).
The bound on total left-class load gives the required mean.
The ratio \(U/W\) grows by a positive power of \(n\) since
\(R\Delta=o(H_*)\) and \(E\lambda\mu=o(H_*)\),
with exponents \(288/625+51/100<1\) and \(576/625+77/1000<1\).
The added ceiling is harmless since \(E=o(H_*)\). The sum of expected potentials passes
the test for all sufficiently large \(n\), independently
of the eligible left allocation. The final maximum word-pair
load is thus at most \((1001/1000)^2 M/E\).
Round it up to a multiple \(h_0\) of \(L\). The algorithm
also checks \(200E h_0\le201M\). This holds eventually because
\((1001/1000)^2<201/200\) and \(LE=o(H_*)\).
All choices are deterministic.

For a fixed unordered pair of symbols in every coordinate,
if exactly \(b\) coordinates have unequal symbols there are
\(2^b\) compatible ordered word pairs. Group their padded
slots into packets, with \(L/2^b\) slots from each in
each packet. This is possible since \(h_0\) is a multiple
of \(L\). The bit at position \(i\) of a slot number
specifies orientation for unequal symbols in coordinate \(i\)
and distinguishes copies for equal symbols. Each real edge
has both ports in the same slot, while padded slots have no
real ports. There are \(h_0E/L\le201M/(200L)\) packets.
In any one coordinate and for a given symbol, there are
at most \(h_0E/r\le201M/(200r)\) real ports in that class
on either side, since the padded word pairs put exactly
a fraction \(1/r\) of the slots in each class.

**Deformation.** Put \(\alpha=2L\) and
\(S=\{-L,\ldots,L-1\}\), \(C(T)=\prod_{q\in S}(T-q)\).
For row slot \(x\) and column slot \(y\) of the same packet
use
\[
 W_{xy}(T)=\frac{C(T)}{C'(0)(T-y+x)}.
\]
Cancel the indicated factor from the numerator. Use zero
between packets, and only the rows and columns of real
ports. Thus \(W(0)\) is the ordinary edge identification
matrix, since the two ports of each edge have the same
slot. Write \(X,Y\) for the independent Boolean assignments
of column and row ports, \(B(X)\) and \(A(Y)\) for the
products of their lifted tensor entries, and
\(l_0(v)=1-v,\ l_1(v)=v\). Consider
\[
 F(T)=\sum_{X,Y}B(X)A(Y)\prod_x l_{Y_x}\big((W(T)X)_x\big).
\]
It has degree at most \(M(2L-1)\) over \(K\). The value at
zero is the desired contraction over the lifted entries.

At each \(t\in S\) the polynomials \(W_{xy}(t+\alpha z)\)
have coefficients in \(\mathcal O\). The set \(S\) is a
complete residue system modulo \(2L=2^{a+1}\).
Thus the multiset of valuations \(v_2(t-q)\) for
\(q\in S\setminus\{t\}\) is independent of \(t\), and every
such valuation is at most \(a\). In the numerator, take
the factor \(\alpha z\) at \(q=t\) and pull out
\(2^{v_2(t-q)}\) from each other factor. The latter powers
cancel exactly the power of two in \(C'(0)\). To obtain
\(W_{xy}\), omit \(q=y-x\) from the outset. If it is \(t\),
the factor \(\alpha z\) is removed and the result is
integral. Otherwise the remaining \(\alpha z\) supplies
the omitted power of two. In particular
\(C(t+\alpha z)/C'(0)\) is divisible coefficientwise by
\(2^{a+1}\). The same cancellation gives a polynomial
algorithm for evaluating each matrix entry modulo any
precision. Invert only the odd part of the scalar
denominator. The polynomial \(F(t+\alpha z)\) is also
integral by the expression above.

**Recovery from local coefficients.** This step also fixes
the precisions to be used in the recursive evaluations.
Let \(h=\lceil M/(u-1)\rceil\).
For \(t\in S\setminus\{0\}\) with \(i=v_2(t)\), put
\[
 q_t=h\max(0,u-i),\qquad D_t=L/2^i,\qquad
 p_t=p+6hD_t+3M(a+1).
\]
Here \(p\) is the call's required precision. Use only
nodes with \(q_t>0\). For each used valuation \(i\), there are \(L/2^i\) grid
points of that valuation. Thus the sum of multiplicities is
\[
 Lh\sum_{i=0}^{u-1}(u-i)2^{-i}
    =Lh(2u-2+2^{1-u})\ge 2ML>\deg F.
\]
The finite sum follows by summing the geometric series once
for each of the \(u\) terms. Also \(h\le3M/u\) and \(q_t\le3M\),
using \(4\le u\le M\).
Let
\[
 E_t(T)=\prod_{v\in S\setminus\{0,t\}}
              \left(\frac{T-v}{t-v}\right)^{q_v}.
\]
The exact Hermite formula gives
\[
 F(0)=
 \sum_{t:q_t>0} E_t(0)
       \left[\frac{F(t+\alpha z)}{E_t(t+\alpha z)}
       \right]_{<q_t}\bigg|_{z=-t/\alpha}.
\]
For proof, replace 0 by \(T\) in the right side and
substitute \(z=(T-t)/\alpha\). Each summand vanishes
to the prescribed order at every other node. At its own
node it agrees with \(F\) to order \(q_t\).
All terms have degree less than the sum of multiplicities.
The difference is therefore zero by polynomial division.
In local coordinates \(E_t(t+\alpha z)\) has constant
term one and other coefficients in \(\mathcal O\), since
\(v_2(t-v)\le a\). Its reciprocal to the required order
is obtained by integral coefficient recursion.

The only loss from the rational weights is bounded as follows.
Write \(i=v_2(t)\) and \(D=D_t\) for an active node,
and \(q(i)=h\max(0,u-i)\). Then
\[
 v_2(E_t(0))
 =D\sum_{j=1}^{a-i}\frac{j}{2^j}
          \big(q(i+j)-q(i)\big)\ \ge\ -6hD .
\]
Values \(v\) with \(v_2(v)<i\) have the same valuation as
\(t-v\), hence contribute zero. For \(1\le j\le a-i\),
there are \(D/2^j\) choices with \(v_2(v)=i+j\), in which
case \(v_2(t-v)=i\). There are \(D/2^j\) choices with
\(v_2(t-v)=i+j\), in which case \(v_2(v)=i\).
These are the counts of residues of each valuation in the
grid modulo \(2^{a+1}\). The remaining nonzero differences
have no valuation difference. This gives the equality.
The taper satisfies \(q(i+j)-q(i)\ge-hj\), and the sum
of \(j^2/2^j\) for \(j\ge1\) is 6 by differentiating the
geometric series twice. Finally evaluation at \(z=-t/\alpha\)
loses at most \(3M(a+1)\) powers of two by the degree bound
on the truncated polynomial. Therefore knowing the first
\(q_t\) coefficients of \(F(t+\alpha z)\) modulo \(2^{p_t}\)
suffices for the sum to recover \(F(0)\) modulo \(2^p\).

This recovery is implementable with polynomial bit work.
Form the local reciprocal modulo \(2^{p_t}\). In the final
linear combination use integer coordinate lifts and exact
rational multipliers \(E_t(0)(-t/\alpha)^j\). Each multiplier
is a product with polynomially many factors of polynomial
bit length, since \(q_t\le3M\) and \(L\) is polynomial.
A common denominator formed by multiplying the individual
denominators also has polynomial bit length. The resulting
coordinates are in \(\mathbb Z_{(2)}\), because their
difference from the true integral coordinates is divisible
by \(2^p\) in \(\mathcal O\), by the loss estimate.
Cancel denominator powers of two before reducing modulo
\(2^p\), then invert its odd part. To get the local
coefficients from values, interpolate the entire polynomial
\(F(t+\alpha z)\) at \(M(2L-1)+1\) of the distinct
binary-coordinate lifts. This is valid modulo \(2^{p_t}\)
by the unit differences, and the number of points is smaller
than \(2^e\) eventually since \(M(2L-1)+1=O(n^{1+48/625})\).

For time accounting, each child uses precision \(p_t\).
At active depth \(d\) the inherited precision is at most
\(O(n\lambda^2 2^{a_{d-1}})\). This follows by summing the
preceding increments over \(O(\log\lambda)\) levels, using
\(M\le(801/100)n\), \(h\le3M/u\), and \(D_t\le2^{a_d}\)
at each previous level. At the root it holds by the choice
of \(p_0\). Since \(i<u\) on used nodes,
\(D_t\ge2^{a_{d-1}+\sigma}\ge\lambda^8 2^{a_{d-1}}\).
Since \(u=O(\lambda)\), \(a=O(\lambda)\), and
\(M>H_*\ge n/\sqrt\lambda\), uniformly for large \(n\) we have
\(p=o(MD_t/u)\) and \(3M(a+1)=o(MD_t/u)\).
Moreover \(h=(1+o(1))M/u\) uniformly, since both
\(u\to\infty\) and \(u/M\to0\) uniformly. Consequently
\[
 p_t\le (601/100) M D_t/u
\]
eventually.
All precisions, including the leaf precisions, are polynomial
in \(n\).

**One evaluation and its children.** Fix a used \(t\) and a
lifted interpolation point \(\zeta\) and evaluate at
\(T=t+\alpha\zeta\) modulo \(2^{p_t}\). Let \(i=v_2(t)\),
\(D=D_t\). Groups are the symbols in coordinate \(i\).
The matrix at \(T=t\) has nonzero entries only for slot
pairs \(y-x=t\). Such a difference flips bit \(i\),
so in a packet with unequal symbols in coordinate \(i\)
the two endpoints are in the same group. Equal symbols
already form a single group. Call entries within one group
local and keep them in full.

For a packet with unequal symbols, columns split into tiles
\(y=y_0+2^{i+1}j\) for \(0\le y_0<2^{i+1}\). A tile
has a fixed column group. For a row \(x\) in the other
group, the \(i\)-th bits of \(x\) and \(y_0\) are equal.
Thus \(v_2(t-y_0+x)\le i\), since a difference equal to
\(t\) modulo \(2^{i+1}\) would flip bit \(i\).
Putting \(J=T-y_0+x\), its normalized odd part is
a unit at precision \(p_t\). Expand the crossing entry
as the geometric series
\[
 W_{xy}(T)\equiv
   \sum_{b\ge0,\ b+1<p_t}
   \frac{C(T)}{C'(0)J}\left(\frac{2^{i+1}}{J}\right)^b j^b
      \pmod {2^{p_t}}.
\]
Indeed the first fraction is divisible by \(2^{a+1-i}\),
and the ratio is divisible by 2. This also proves the
modular truncation, and both fractions are computable
by cancelling known powers of two and inverting the
remaining units. The first fraction may equivalently
be evaluated as the polynomial entry for the virtual
column slot \(y_0\). The first term uses \(j^0=1\).

Introduce one variable per packet, tile and \(b\)
in this formula, of weight \(b+1\). Its substitution
is \(\sum_y j^b X_y\) over the real columns in that tile.
It has a single source group from the column and a
single target group for its row coefficients. Use zero
for an empty sum. The coefficient of a variable in
each row form is divisible by two to its weight.
At coordinate \(i\), exactly the fraction \(63/64\) of
the \(E h_0\) padded slots have unequal symbols. Each packet
is entirely in one of the equal or unequal cases. Only
unequal packets introduce crossing variables, so their count
of variables of any one weight is at most
\((63/64)(201M/(200L))2^{i+1}\). In the product of affine
row factors, a monomial with exponents \(\boldsymbol\beta\)
is divisible by \(2^{\sum_z w_z\beta_z}\)
coefficientwise. Enumerate only tuples with
\(\sum_z w_z\beta_z<p_t\).
For any \(\theta>0\) their number has natural logarithm
at most
\[
 \theta p_t+\frac{63\cdot201M}{64\cdot100 D}\sum_{j\ge1}-\ln(1-e^{-\theta j})
 \le \theta p_t+\frac{327M}{100 D\theta}.
\]
The first bound uses the product of geometric generating
series after weighting each tuple by
\(\exp(\theta(p_t-\sum_z w_z\beta_z))\).
For the second, expand the inner logarithm and sum in \(j\),
giving \(\sum_{h\ge1}1/(h(e^{\theta h}-1))\le
\theta^{-1}\sum_{h\ge1}h^{-2}\).
The first sixteen terms plus the integral bound \(1/16\)
for the tail give a sum below \(33/20\), and
\((63\cdot 201)/(64\cdot100)\cdot(33/20)<327/100\).
Choose \(\theta=\sqrt{327M/(100 Dp_t)}\) in the estimate.
The base-two logarithm is then at most
\(2\sqrt{327Mp_t/(100 D)}/\ln 2<(64/5)M/\sqrt u\),
by \(p_t\le (601/100)MD/u\) and \(\ln 2>693/1000\).
The first three terms of
\(2\sum_{j\ge0}3^{-2j-1}/(2j+1)\) give the latter inequality,
and the series equals \(\ln 2\) by integrating a geometric series.
No approximation to \(\theta\) is part of the algorithm.
The tuples are enumerated with polynomial delay by
choosing successive exponents within the remaining
weight budget. Every feasible partial choice extends
by zeros, so the number of partial choices is bounded
by the full tuple count times the number of variables
plus one.

For each tuple, build a child for each group. Keep every
original vertex of that group as a vertex on one side,
with its incident ports and current lifted tensor.
On the other side place a vertex for each packet,
linked to its real ports in that group. Its local
entry on the retained bits is the product of two factors.
First take the coefficient for the tuple's target exponents
in the product of the group's row factors of that packet,
with crossing variables still formal and with the local
column bits substituted. Then multiply by all the
source substitutions for that group and packet raised to
their respective exponents. Empty products are one.
If a target variable is absent, a required positive
exponent yields zero. Each mode has only one target, so
taking the full coefficient separates into these target
coefficient operations. Its substitution depends only on
its source group. Thus, after inserting the substitutions
and summing over the independent bits, the contribution
of a tuple is exactly the product of the group child
contractions modulo \(2^{p_t}\).
Summing the products over all the permitted tuples
recovers \(F(t+\alpha\zeta)\). This follows by distributing
the polynomial expression for \(F\) and discarding the
terms shown divisible by \(2^{p_t}\).

The group port bounds give each child at most
\(402M/(200r)<M/31\) edges. Old vertices retain their degrees,
and new packet vertices have at most \(2L\le\Delta\)
incident bits. Every child edge has a packet endpoint,
so each pair of vertices shares at most \(2L\le\mu\) edges.
The child invariants follow. A new tensor is
specified by its packet, mode indices, tuple, interpolation
point and creation precision. It has a direct entry algorithm.
For the target coefficient, enumerate one term from each
affine row factor, at most \(L\) factors with polynomially
many terms each, and sum the terms with the correct
exponents. Source powers use modular squaring. The entry
therefore takes \(2^{O(L\log n)}\) time with polynomial
storage. A retained tensor can continue to use the
description of its own creation, evaluated modulo that
precision and then lifted as specified above. In particular
this entry algorithm does not recursively invoke a previous
tensor-entry algorithm. All descriptions and working
numbers stay polynomial in \(n\) on each active path.

**Full cost.** For \(n\) sufficiently large, the root uses
the bipartite algorithm. At a leaf directly enumerate
\(2^M\) edge assignments and sum the products of vertex
entries. From the leaf recursion upward, the tuple formula,
local interpolation and final recovery prove correctness.
Small instances and the fallback checks always preserve
correctness by exact summation modulo the required precision.

The interpolation nodes, points, and group choices contribute
only polynomial factors in the branching count. Uniformly on
active calls, \(u_d\ge (999/1000)\epsilon\lambda/10^d\)
eventually, since the unrounded \(u_d\) tends to infinity
uniformly. In particular \(\sqrt{1000/(999\epsilon)}<381/100\).
The per-depth tuple exponent is at most
\[
 \frac{64}{5}\cdot\frac{381}{100}\cdot\frac{801}{100}
      \frac{n}{\sqrt\lambda}\left(\frac{\sqrt{10}}{31}\right)^d .
\]
The geometric sum is below \(557/500\), since
\(\sqrt{10}/31<57/557\). The summed exponent is below
\(436\,n/\sqrt\lambda\), since
\((64/5)(381/100)(801/100)(557/500)<436\).
Polynomial factors across \(O(\log\lambda)\) levels
contribute only \(O(\lambda\log\lambda)\) more to the
logarithm of the total number of calls. Within each call
the enumeration and arithmetic cost polynomial time per
listed item in addition to the evaluated children.
Polynomial overheads include recovery and packet setup.
The leaf entry costs and the leaf assignment bound add
at most \(H_*+O(n^{48/625}\log n)+O(\log n)\) to this
time exponent. Hence the total per-query time is at most
\[
 2^{\,436\,n/\sqrt\lambda+O(n/\sqrt\lambda)}
\]
where the latter contribution is in fact
\(H_*+o(n/\sqrt\lambda)\), with \(H_*\le 2n/\sqrt\lambda+1\)
eventually. The constant in the leading count estimate
is explicit. The \(o(n/\sqrt\lambda)\) includes all
remaining polynomial bit work.

Use a depth-first schedule, retaining the active descriptions,
one partial product or sum per loop and the interpolation data
needed at active calls. The descriptions are immutable from
creation and can be retained as polynomial-size tape records.
There are \(O(\log\lambda)\) recursion levels and all data
per level have polynomial size. Counts use the indicated
precision at each step. Even direct leaf summation uses only
one Boolean assignment, an accumulator and shared work area.
Thus the algorithm uses polynomial space. Sequential tape
scans for indexing and binary arithmetic multiply individual
polynomial costs by other polynomial factors only. The bound
on the number of calls and the entry-evaluation exponent already
charge these factors at each use.

For \(N\ge2\), check \(r=2,3,\ldots,n\) in order using the counts
with length \(r\) and \(k=r-1,x=1\), to locate the first bit length with a divisor
of that length. Keep that length fixed. Extend the prefix by 0 whenever the
corresponding next-prefix count is positive, and by 1 otherwise.
A divisor exists by the choice of \(r\), and this obtains the
minimum divisor greater than 1. That divisor is prime,
since any proper factor would be a smaller divisor of \(N\).
At most \(2n\) counts and polynomial extra bit work suffice.

## Simulation in the required model

The algorithm can run on a fixed finite-alphabet multitape Turing
machine with polynomial overhead per enumerated work item.
Records are binary strings separated by delimiters, and counters,
labels, group maps, coefficient tables, running products, and
recursion frames are stored as strings on its work tapes.
At any point there are at most \(O(1+\log\lambda)\) active
contraction frames, each of polynomial size. The enumerations
can keep their current counters, products and partial sums
without storing their completed terms. The bit counts above
are at most polynomial per frame, so indexing any recorded
array by sequential tape scans, with binary counters, takes
polynomial overhead per access. Implement the arithmetic by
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
with finite stack alphabets. The polynomial tape factors have
already been charged and the TM2 translation has constant
overhead plus linear cleanup.

## The explicit exponent coefficient

The prefix procedure makes at most \(2n\) calls and a polynomial
amount of extra binary work. The machine prints the binary value of
the smallest divisor greater than one. The logarithm of total
time, including the tape work and TM2 representation, is at most
\[
 436\,n/\sqrt{\lambda}+H_*+o(n/\sqrt{\lambda})
\]
for all large enough \(n\), by the stated branching count and
the polynomial factors. Because \(\lambda\ge\log_2 n\) and
\(H_*\le 2n/\sqrt\lambda+1\) eventually, this is bounded
by \(440\, n/\sqrt{\log_2 n}\) for all sufficiently
large \(n\). Smaller lengths can be included in the outer
Big-O constant if desired. This proves the coefficient of
the declared upper envelope directly. The exponential-rate
projection is zero, as this exponent divided by \(n\) tends
to zero. The coarse envelope \(O(2^n)\) follows as well.
