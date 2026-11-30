# Explicit half-logarithmic deterministic factoring bound

One fixed finite-alphabet Mathlib TM2 computes \(\mathrm{Nat.minFac}\)
on all natural inputs in **O(2^(8000000*n/sqrt(log2 n)))** steps.
Here \(n=\operatorname{length}(\mathrm{encodeNat}(N))\), the logarithm
is base two, and the eventual bound applies to \(n\ge2\). On 0 and 1
the conventional outputs are 2 and 1.

The multiplication network is the two-stage Fourier construction
used by Rudich and Rousseau. The contraction is the Cauchy and tapered
Hermite method, specialized below to the needed scalar ring and input
graph with explicit constants. Begin by implementing the convention
on 0 and 1. For \(N\ge2\), compute requested divisor-prefix counts by the
following uniform algorithm.

## Representation of network values

For a network, a vertex \(a\) has a finite state set \(S_a\) and a
weight \(W_a(s)\). An edge \(a<b\) with width \(c_{ab}\) contributes
\(\sum_{\theta\in\{0,1\}^{c_{ab}}} f_{ab}(s_a,\theta) h_{ab}(s_b,\theta)\).
The value is the sum over all states of the product of vertex weights
and edge contributions in a commutative ring. Distribute all the edge
sums first. The equivalent expression has a single bit string for each
unordered edge, which both endpoints use.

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

## Boolean network for the divisor prefix

Turn the preceding state network into a Boolean edge assignment problem.
Use one Boolean edge for each message bit. For each bit in a vertex's
state encoding add a Boolean edge to a private leaf with constant
weight one. The vertex predicate reads its own state bits and all its
message bits, rejects invalid residue encodings, and performs its
local weight and message equality tests. Parallel Boolean edges are
permitted. Each satisfying assignment represents one assignment of
the states and of their uniquely determined message labels. Thus the
contraction, the sum over all edge bits of the product of all vertex
predicates, is the exact prefix count. Subdivide every edge by a
Boolean equality vertex to get a bipartite network. This doubles the
edges and preserves the count.

Here is one explicit size bound. The number of message links is at
most \(5A^2\) from the three complete bipartite layer pairs, the
\(A^2\) inverse-to-carry links and the carry chain. Thus their bit
count is at most \(5A^2w\). The two factor layers use \(2b^2\)
state bits in total. The middle, inverse and carry layers use
at most \(5A^2w\) state bits in total. As \(H^4\le4n\),
\(w=8H^2+1\le9H^2\) and \(A=2H\), the subdivided graph has
\[
 M_0\le2(2b^2+10A^2w)\le2944n<3000n.
\]
Every vertex degree is \(O(Aw)=O(n^{3/4})\) including state
bits. The graph, the order of ports, and the descriptions of
the predicates all take polynomial bit time to construct. The
predicate evaluation on a prescribed incident tuple was accounted
for in the gate construction.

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
network will have \(M_0<3000n\), maximum degree at most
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
\(H_*= \lceil n/\lfloor\sqrt\lambda\rfloor\rceil\),
\(r=64\), and \(\epsilon=1/420\).
A call with \(M\le H_*\) edges evaluates directly. At an
active call at depth \(d\), use
\[
 u=u_d=\left\lfloor\epsilon\lambda/2^d\right\rfloor,\qquad
 a=a_d=2\sum_{j=0}^d u_j,\qquad
 L=2^a,\qquad E=r^{2a}.
\]
Write \(a_{-1}=0\). Every recursive child below has at most \(M/8\)
edges and degree at most \(\Delta\). Consequently, on active
paths \(H_*<M\le3000n\,8^{-d}\), which implies
\(d\le (\log_2\lambda)/6+O(1)\).
Uniformly on such paths \(u\) is eventually at least
\(\lambda^{4/5}\) and at most \(M\). Also
\(a\le4\epsilon\lambda\), \(L\le n^{1/100}\), and
\(E\le n^{23/200}\) for all sufficiently large \(n\). These
use \(\log_2 E=12a\) and \(48/420<23/200\). In particular
\[
 M\ge 2E^2\Delta,\qquad M\ge LE,\qquad 2L\le \Delta .
\]
These inequalities follow from \(M>H_*\) and
\(19/25+2(23/200)<1\). They can be checked at runtime along
with \(4\le u\le a\), \(u\le M\), the actual maximum degree
bound and the interpolation point capacity. At smaller sizes, or when a checked
condition fails, direct summation remains a correct
fallback. For sufficiently large \(n\) the displayed
bounds apply at every active call by induction on depth
using the child invariants. All parameters use integer
arithmetic. For example \(\Delta\) is computed by testing
25th powers against \(n^{19}\).

**Balanced packets.** Label every vertex on each of the two
sides by a word of length \(a\) over \(r\) symbols.
For a pair of words let \(X_\eta\) be the number of edges
with that pair of endpoint labels. Under independent uniform
vertex labels,
\[
 \mathbb E\sum_\eta (X_\eta-M/E)^2\le 2M\Delta.
\]
To see this, expand the sum as \(\sum_\eta X_\eta^2-M^2/E\).
It compares ordered pairs of edges by whether their word pairs
agree. For disjoint edges the probability is \(1/E\).
At most \(2M\Delta\) ordered pairs share a vertex, counting
parallel and repeated edges, and their excess probability
is at most one. Fix the labels one vertex at a time using
conditional expectation. For each candidate next label,
compute the expected sum exactly by iterating ordered pairs.
Each probability concerns at most four vertices, whose
unfixed labels can also be enumerated in polynomial time
since \(E\le n^{23/200}\). Some candidate does not increase
the conditional expectation, as its average over the
choices equals the previous one. Choose the first minimizer.

Every pair load is now at most \(M/E+\sqrt{2M\Delta}\).
Pad the pair classes to a common height \(h_0\), rounding
the maximum load up to a multiple of \(L\). The parameter
inequalities show \(h_0\le 3M/E\).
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
is at most \(h_0E/r\le 3M/r\), by counting the padded slots.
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
Let \(h=\lceil 16M/(15u-11)\rceil\).
For \(t\in S\setminus\{0\}\) with \(i=v_2(t)\), put
\[
 q_t=h\max(0,u-i),\qquad D_t=L/2^i,\qquad
 p_t=p+6hD_t+3M(a+1).
\]
Here \(p\) is the call's required precision. Use only
nodes with \(q_t>0\). The numbers of nodes at valuations 0, 1, 2 and 3 are
\(L,L/2,L/4,L/8\), respectively. They contribute at least
\(Lh(15u-11)/8\ge 2ML>\deg F\).
Also \(h\le3M/u\) and \(q_t\le3M\), using \(4\le u\le M\).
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
than \(2^e\) eventually since \(M(2L-1)+1=O(n^{1+1/100})\).

For time accounting, each child uses precision \(p_t\).
At active depth \(d\) the inherited precision is at most
\(n\lambda^{O(1)}2^{a_{d-1}}\). This follows by summing the
preceding increments over \(O(\log\lambda)\) levels, using
\(M\le3000n\), \(h\le3M/u\), and \(D_t\le2^{a_d}\)
at each previous level. At the root it holds by the choice
of \(p_0\). Since \(i<u\) on used nodes,
\(D_t\ge2^{a_{d-1}+u}\). With \(M>H_*\) and
\(u\ge\lambda^{4/5}\), uniformly for large \(n\) we have
\(p=o(MD_t/u)\) and \(3M(a+1)=o(MD_t/u)\).
Moreover \(h=(16/15+o(1))M/u\) uniformly, since both
\(u\to\infty\) and \(u/M\to0\) uniformly. Consequently
\[
 p_t\le 7 M D_t/u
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
 \theta p_t+
 \frac{6M}{D}\sum_{j\ge1}-\ln(1-e^{-\theta j})
 \le \theta p_t+\frac{12M}{D\theta}.
\]
The first bound uses the product of geometric generating
series after weighting each tuple by
\(\exp(\theta(p_t-\sum_z w_z\beta_z))\).
For the second, expand the inner logarithm and sum in \(j\),
giving \(\sum_{h\ge1}1/(h(e^{\theta h}-1))\le
\theta^{-1}\sum_{h\ge1}h^{-2}\le2/\theta\).
With \(\theta=\sqrt{M/(Dp_t)}\), the base-two logarithm is
at most \(26\sqrt{Mp_t/D}\le69M/\sqrt u\).
Use \(\ln2>1/2\) and \(p_t\le7MD/u\) here.
The tuples are enumerated with polynomial delay by
choosing successive exponents within the remaining
weight budget. Every feasible partial choice extends
by zeros, so the number of partial choices is bounded
by the full tuple count times the number of variables
plus one. No approximation to \(\theta\) is part of
the algorithm.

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
incident bits. The child invariants follow. A new tensor is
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
\(d\), \(u_d\ge \epsilon\lambda/(2^{d+1})\) for all
sufficiently large \(n\), so the tuple exponent is at most
\[
 69\sqrt{2/\epsilon}\,3000\,
          \frac{n}{\sqrt\lambda}(\sqrt2/8)^d .
\]
With \(\sqrt{2/\epsilon}<29\) and
\(\sum_{d\ge0}(\sqrt2/8)^d<5/4\), the summed exponent
is less than \(7600000\, n/\sqrt\lambda\).
Polynomial factors across \(O(\log\lambda)\) levels
contribute only \(O(\lambda\log\lambda)\) more to the
logarithm of the total number of calls. Within each call
the enumeration and arithmetic cost polynomial time per
listed item in addition to the evaluated children.
Polynomial overheads include recovery and packet setup.
The leaf entry costs and the leaf assignment bound add
at most \(H_*+O(n^{1/100}\log n)+O(\log n)\) to this
time exponent. Hence the total per-query time is at most
\[
 2^{\,7600000\,n/\sqrt\lambda+O(n/\sqrt\lambda)}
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
 7600000\,n/\sqrt{\lambda}+H_*+o(n/\sqrt{\lambda})
\]
for all large enough \(n\), by the stated branching count and
the polynomial factors. Because \(\lambda\ge\log_2 n\) and
\(H_*\le 2n/\sqrt\lambda+1\) eventually, this is bounded
by \(8000000\, n/\sqrt{\log_2 n}\) for all sufficiently
large \(n\). Smaller lengths can be included in the outer
Big-O constant if desired. This proves the coefficient of
the declared upper envelope directly. The exponential-rate
projection is zero, as this exponent divided by \(n\) tends
to zero. The coarse envelope \(O(2^n)\) follows as well.
