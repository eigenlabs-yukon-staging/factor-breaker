# Explicit half-logarithmic deterministic factoring bound

One fixed finite-alphabet Mathlib TM2 computes \(\mathrm{Nat.minFac}\)
on all natural inputs in **O(2^(9500*n/sqrt(log2 n)))** steps.
Here \(n=\operatorname{length}(\mathrm{encodeNat}(N))\), the logarithm
is base two, and the eventual bound applies to \(n\ge2\). On 0 and 1
the conventional outputs are 2 and 1.

The multiplication network uses a rectangular two-stage Fourier
transform, with the incident messages determining all gate inputs. The contraction is the Cauchy and tapered
Hermite method, specialized below to the needed scalar ring and input
graph with explicit constants. Begin by implementing the convention
on 0 and 1. For \(N\ge2\), compute requested divisor-prefix counts by the
following uniform algorithm.

## Rectangular multiplication network with compact ports

The Boolean network below counts divisors \(d\) of \(N\ge2\) with
\(\lfloor d/2^k\rfloor=x\), for \(0\le k\le n\). It directly uses
message words as the states seen by its vertices. The only variables
summed over are the bits on network edges. Its vertex functions are
predicates of their incident messages.

Let \(B\) be the least power of two with \(B^{100}\ge n^{49}\).
Use \(B\) digits per factor, each of \(b=\lceil n/B\rceil\) bits,
with digit base \(D=2^b\). The transform length is \(T=2B=AC\).
For \(t=\log_2 T\) take \(A=2^{\lceil t/2\rceil}\) and
\(C=2^{\lfloor t/2\rfloor}\). We use this construction for
\(n\ge16\), when \(A,C\ge2\), and use direct trial division at
smaller lengths. All parameters can be computed with integer
arithmetic. Reject a query with \(x\ge 2^{Bb-k}\) with count
zero, since a factor fits in \(Bb\) bits.

Set
\[
 \kappa=\left\lceil\frac{2b+\log_2 B+1}{B}\right\rceil,\qquad
 m_0=2^{\kappa B}+1,\qquad \omega=2^\kappa\bmod m_0 .
\]
Use length \(w=\kappa B+1\) bit strings for canonical residues
in \([0,m_0)\). Then \(\omega^{T/2}=-1\),
\(\omega^T=1\) and \(T\) is invertible in this odd-modulus ring.
For the transform \(\widehat X_j=\sum_i X_i\omega^{ij}\),
inversion uses \(\omega^{-1}\) and a factor \(T^{-1}\).
Indeed if \(j\) is nonzero modulo \(T\), then for \(v=v_2(j\bmod T)\)
the shift by \(T/2^{v+1}\) negates the summand.
Pair the two halves of each consecutive block of twice the
shift to see that the sum over \(i\) vanishes. At multiples
of \(T\) the sum is \(T\). Expanding the double sum proves
inversion. Expanding the product of transforms and inverting
similarly gives cyclic convolution. The inputs have zero
digits at indices \(B,\dots,T-1\), so the product needs
no cyclic wrap. Every ordinary coefficient is at most
\(B(D-1)^2<m_0\) by the choice of \(\kappa\), so a modular
coefficient in a valid assignment equals the ordinary
coefficient in its canonical representative.

Write \(i=r+A s\) with \(r<A,\ s<C\), and write transform
index \(k'=k_1+C k_2\) with \(k_1<C,\ k_2<A\).
The two-stage transform uses
\[
 F_{r,k_1}(X)=\omega^{r k_1}
      \sum_{s=0}^{C-1}X_{r+A s}\omega^{A s k_1},
 \qquad
 \widehat X_{k_1+C k_2}
     =\sum_{r=0}^{A-1}F_{r,k_1}(X)\omega^{C r k_2}.
\]
After multiplying the sums, the missing exponent
\(A s C k_2\) is a multiple of \(T\), proving the equality.

Use the following layers and predicate checks. Every
message is shared as its bits by its two endpoints.
A predicate that reads a residue verifies the given integer
is in \([0,m_0)\).

- In each of two factor layers the \(A\) vertices send one
  \(F_{r,k_1}\)-word to each of the \(C\) middle vertices.
  A factor vertex reads those words on its incident edges
  and multiplies them by \(\omega^{-r k_1}\).
  This vector is a length-\(C\) transform with root
  \(\omega^A\) of its digit list \(X_{r+A s}\).
  The inverse exists by the same pairing proof, since
  \((\omega^A)^{C/2}=-1\) and \(C\) is a power of two.
  Invert and check that the reconstructed digit is below
  \(D\) whenever \(r+A s<B\), and zero otherwise.
  At the first factor also check that its digit bits at
  positions \(\ge k\) equal those of the requested prefix
  \(x\) after shifting by \(k\). The local check can read
  that prefix from its vertex description.
  The vector of words and the list of digits determine
  each other uniquely. Thus no extra state bits are needed
  at the factor vertices.
- Middle vertex \(k_1\) reads the two sets of \(A\) words
  from the factor layers. It computes the two second-stage
  transforms via the formula above, and their product
  \(J_{k_2}\) for each \(k_2<A\).
  To inverse vertex \(j_1<A\) it sends the inverse first-stage
  word
  \[
    I_{k_1,j_1}=\omega^{-k_1 j_1}
              \sum_{k_2=0}^{A-1}J_{k_2}\omega^{-C k_2 j_1}.
  \]
  The predicate reads and checks those outgoing words.
- Inverse vertex \(j_1\) reads all \(C\) middle messages
  and checks the coefficient word at each carry vertex
  \(j=j_1+A j_2\), for \(j_2<C\). This is the second inverse
  stage, \(
    z_j=T^{-1}\sum_{k_1=0}^{C-1} I_{k_1,j_1}\omega^{-A k_1 j_2}
  \).
- Carry vertex \(j\) reads \(z_j\) and carry-in \(c_j\) and
  checks the digit of \(N\) at position \(j\) equals
  \((z_j+c_j)\bmod D\). The carry-out is
  \(c_{j+1}=\lfloor(z_j+c_j)/D\rfloor\).
  At the first and last vertex impose \(c_0=c_T=0\)
  with constants at the respective ends. For consecutive
  vertices share the carry word in
  \(w_c=b+\log_2 B\) bits. In a correct multiplication,
  \(c_j\le B(D-1)\) by induction, because
  \(z_j\le B(D-1)^2\). This is below \(2^{w_c}=BD\).
  For an arbitrary input tuple the check on an outgoing
  edge is equality of the actual integer, including
  rejection when it cannot be represented in that width.

Thus each factor pair determines all words uniquely.
The carry equations, after multiplication by \(D^j\)
and summation, give that the two factors multiply to
\(N\). Conversely, for a pair with product \(N\)
the correct digits and carries satisfy all checks and
the final carry is zero because that product is less than
\(D^T\). Since \(N\ge2\), the factors are both positive.
Each divisor in the prefix has exactly one cofactor,
and both fit in \(Bb\) bits. The number of satisfying
edge assignments is precisely the number of eligible
divisors. In local predicates, all sums, loops, bit scans
and modular operations have polynomial cost in \(n\).
For instance each transform stage uses at most polynomially
many terms and modular squarings on \(O(w)\)-bit residues.
Inverse powers use \(\omega^{-1}=\omega^{T-1}\), and
inverses of the powers of two \(C,T\) can be computed
by powers of \((m_0+1)/2\).

## Bipartition and edge accounting

A word of width \(w\) or \(w_c\) gives that many Boolean edges.
Place the factor and inverse vertices on the left, and the
middle vertices on the right. Place the even carry vertices
on the right and the odd ones on the left. The carry-chain
links then already join opposite sides. The only links
requiring subdivision are those from an inverse vertex to
an odd carry vertex. Subdivide each of their bits into
two edges joined by an equality vertex. This preserves
the count because a used bit extends in exactly one way
to the equal bits on its subdivided edge. There are exactly
\(T/2\) such coefficient links. The three complete layer
pairs have \(T\) words each, and there are \(T\) total
coefficient links and \(T-1\) carry links. It follows that
the number \(M_0\) of Boolean edges is
\[
 M_0=(9/2)T w+(T-1)w_c .
\]

By the choice \(B=\Theta(n^{49/100})\), one has
\(Bb=n+O(B)\) and \(B/b=O(n^{-1/50})\).
Therefore \(\kappa B=2b+O(B+\log_2 B)=2b+o(b)\),
so \(Tw=(4+o(1))n\), \(Tw_c=(2+o(1))n\), and
\(M_0=(20+o(1))n<21n\) eventually. The degrees are
\(O((A+C)w)=O(n^{151/200})\), or 2 at an equality vertex.
The exponent follows from
\(A,C=O(n^{49/200})\) and \(w=O(n^{51/100})\).
All edges and the order of ports are uniformly
constructible in polynomial bit time. Each predicate
has a uniform polynomial-time entry evaluation as above.
The count is the sum over Boolean edge assignments of
the product of their local predicates.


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
network will have \(M_0<21n\), maximum degree at most
\(\Delta=\lceil n^{19/25}\rceil\) eventually, and Boolean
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
\(r=64\), and \(\epsilon=1/210\).
Let \(\mu=\lceil n^{13/25}\rceil\) bound edge multiplicity
between any two vertices. This holds at the root for large
\(n\) since each message width is \(O(n^{51/100})\);
the subdivided individual bits use distinct equality vertices.
A call with \(M\le H_*\) edges evaluates directly. At an
active call at depth \(d\), use
\[
 u=u_d=\left\lfloor\epsilon\lambda/4^d\right\rfloor,\qquad
 a=a_d=2\sum_{j=0}^d u_j,\qquad
 L=2^a,\quad R=r^a,\quad E=R^2 .
\]
Write \(a_{-1}=0\). The child graph below has at most
\(3M/32\) edges, degree at most \(\Delta\) and multiplicity
at most \(\mu\). Consequently, on active paths
\(H_*<M\le21n(3/32)^d\). This implies
\(d\le (\log_2\lambda)/(2\log_2(32/3))+O(1)\).
As \(\log_2(32/3)>3\), uniformly on active paths
\(u\ge\lambda^{2/3}\) and \(u\le M\) for sufficiently large
\(n\). Also \(a\le(8/3)\epsilon\lambda\).
It follows that \(L\le n^{13/1000}\) and \(E\le n^{153/1000}\)
eventually, since \((8/3)/210<13/1000\) and \(32/210<153/1000\).

In particular the following inequalities hold eventually:
\[
 M\ge E^2(\mu+2\Delta/R),\qquad
 M\ge LE,\qquad 2L\le\min(\Delta,\mu).
\]
For the first inequality \(E^2\mu=O(n^{2(153/1000)+13/25})\)
and \(E^2\Delta/R=E^{3/2}\Delta=
O(n^{(3/2)(153/1000)+19/25})\), both smaller than \(H_*\) in
order of growth. The other inequalities follow from the same
size bounds. The algorithm checks these inequalities, \(4\le
u\le a\), \(u\le M\), the actual maximum degree and multiplicity,
and interpolation point capacity. A failing check uses direct
summation. For sufficiently large \(n\), all active calls pass
by the root bounds and child invariants. Use only integer
computation for these checks, including cross multiplication
for the first. For example \(\Delta\) is computed by testing
25th powers against \(n^{19}\).

**Balanced packets.** Label each vertex on each side by one
of the \(R\) words of length \(a\) over \(r\) symbols.
For a pair of words let \(X_\eta\) be the number of edges
with that pair of endpoint labels. Under independent uniform
vertex labels the variance sum satisfies
\[
 \mathbb E\sum_\eta (X_\eta-M/E)^2
       \ \le\ M(\mu+2\Delta/R).
\]
Expand the sum as \(\sum_\eta X_\eta^2-M^2/E\) and
consider each ordered pair of edges. Disjoint pairs have
word-pair agreement probability \(1/E\) and contribute zero
after subtracting \(1/E\). Pairs sharing exactly one endpoint
have agreement probability \(1/R\), as the other endpoints
must independently get the same word. There are at most
\(2M\Delta\) such pairs. Pairs sharing both endpoints have
agreement probability one, and there are at most \(M\mu\)
including equality. Using these three contributions proves
the displayed bound. Fix labels one vertex at a time by
conditional expectation. For each candidate next label, compute
the expectation exactly by iterating ordered pairs and
enumerating the labels of at most four concerned vertices.
This is polynomial in \(n\), since \(R\) is polynomial in \(n\).
Select the first minimizer. Its conditional value is at most
the previous value by averaging.

The final maximum load is at most
\(M/E+\sqrt{M(\mu+2\Delta/R)}\le2M/E\).
Pad the pair classes to a common height \(h_0\), rounding
up the maximum load to a multiple of \(L\). Then \(h_0\le3M/E\).
Fix an unordered pair of symbols in each coordinate.
If exactly \(b\) of these pairs have unequal symbols, there
are \(2^b\) compatible ordered label pairs. In every packet
take \(L/2^b\) slots from each pair class, keeping all \(L\)
slots. This uses the padded classes evenly, since \(h_0\)
is divisible by \(L\). The bit number \(i\) of a slot
specifies the orientation in coordinate \(i\) when its
symbols differ. With equal symbols it distinguishes copies.
An edge's row and column ports use the same slot.
Padding slots have neither real port. There are at most
\(3M/L\) packets. For any fixed coordinate and group symbol,
the number of real ports with that symbol on either side
is at most \(h_0E/r\le3M/r\), by counting the padded slots.
All this construction is polynomial in \(n\).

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
than \(2^e\) eventually since \(M(2L-1)+1=O(n^{1+13/1000})\).

For time accounting, each child uses precision \(p_t\).
At active depth \(d\) the inherited precision is at most
\(n\lambda^{O(1)}2^{a_{d-1}}\). This follows by summing the
preceding increments over \(O(\log\lambda)\) levels, using
\(M\le21n\), \(h\le3M/u\), and \(D_t\le2^{a_d}\)
at each previous level. At the root it holds by the choice
of \(p_0\). Since \(i<u\) on used nodes,
\(D_t\ge2^{a_{d-1}+u}\). With \(M>H_*\) and
\(u\ge\lambda^{2/3}\), uniformly for large \(n\) we have
\(p=o(MD_t/u)\) and \(3M(a+1)=o(MD_t/u)\).
Moreover \(h=(1+o(1))M/u\) uniformly, since both
\(u\to\infty\) and \(u/M\to0\) uniformly. Consequently
\[
 p_t\le (61/10) M D_t/u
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
There are at most \((3M/L)2^{i+1}=6M/D\)
variables of any fixed weight. In the product of affine
row factors, a monomial with exponents \(\boldsymbol\beta\)
is divisible by \(2^{\sum_z w_z\beta_z}\)
coefficientwise. Enumerate only tuples with
\(\sum_z w_z\beta_z<p_t\).
For any \(\theta>0\) their number has natural logarithm
at most
\[
 \theta p_t+\frac{6M}{D}\sum_{j\ge1}-\ln(1-e^{-\theta j})
 \le \theta p_t+\frac{10M}{D\theta}.
\]
The first bound uses the product of geometric generating
series after weighting each tuple by
\(\exp(\theta(p_t-\sum_z w_z\beta_z))\).
For the second, expand the inner logarithm and sum in \(j\),
giving \(\sum_{h\ge1}1/(h(e^{\theta h}-1))\le
\theta^{-1}\sum_{h\ge1}h^{-2}\).
The first five terms of the latter sum plus the integral
bound \(1/5\) for its tail are below \(5/3\).
Choose \(\theta=\sqrt{10M/(Dp_t)}\) in the estimate.
The base-two logarithm is then at most
\(2\sqrt{10Mp_t/D}/\ln 2<23 M/\sqrt u\),
using \(p_t\le (61/10)MD/u\) and \(\ln 2>69/100\).
For the latter inequality the first two positive terms of
\(2\sum_{j\ge0}3^{-2j-1}/(2j+1)\) suffice, and the series
is \(\ln 2\) by integrating the geometric series.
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
\(6M/r=3M/32<M/8\) edges. Old vertices retain their degrees,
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
only polynomial factors in the branching count. At depth
\(d\), the lower bound \(u\ge\lambda^{2/3}\) uniformly on
active calls absorbs flooring. In particular
\(u_d\ge (20/21)\epsilon\lambda/4^d\) eventually.
Since \(\sqrt{21/(20\epsilon)}<15\), the tuple exponent is
at most
\[
 23\cdot 15\cdot 21 \,
      \frac{n}{\sqrt\lambda}(3/16)^d .
\]
Here the edge bound is \(M\le21n(3/32)^d\).
The sum of these bounds is below \(9000\,n/\sqrt\lambda\)
since \(23\cdot15\cdot21\cdot16/13<9000\).
Polynomial factors across \(O(\log\lambda)\) levels
contribute only \(O(\lambda\log\lambda)\) more to the
logarithm of the total number of calls. Within each call
the enumeration and arithmetic cost polynomial time per
listed item in addition to the evaluated children.
Polynomial overheads include recovery and packet setup.
The leaf entry costs and the leaf assignment bound add
at most \(H_*+O(n^{13/1000}\log n)+O(\log n)\) to this
time exponent. Hence the total per-query time is at most
\[
 2^{\,9000\,n/\sqrt\lambda+O(n/\sqrt\lambda)}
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
with \(k=r-1,x=1\), to locate the first bit length with a divisor
of that length. Then extend the prefix by 0 whenever the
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
 9000\,n/\sqrt{\lambda}+H_*+o(n/\sqrt{\lambda})
\]
for all large enough \(n\), by the stated branching count and
the polynomial factors. Because \(\lambda\ge\log_2 n\) and
\(H_*\le 2n/\sqrt\lambda+1\) eventually, this is bounded
by \(9500\, n/\sqrt{\log_2 n}\) for all sufficiently
large \(n\). Smaller lengths can be included in the outer
Big-O constant if desired. This proves the coefficient of
the declared upper envelope directly. The exponential-rate
projection is zero, as this exponent divided by \(n\) tends
to zero. The coarse envelope \(O(2^n)\) follows as well.
