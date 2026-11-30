# A quantitative bound for the pinned uniform counting engine

Put \(q=11/12\) and \(\alpha=\log_2(12/11)/4>0\).
The bound is **2^{O(n / (log2 n)^alpha)}**, where \(n\) is the length
of Mathlib's binary encoding of the natural input. The machine computes
`Nat.minFac`, with outputs 2 and 1 on 0 and 1 respectively. The asymptotic
constant and finite threshold are absolute for this machine.

## Source and machine bound

The source is Isaac Rudich and Louis-Martin Rousseau's
[Lean development at 5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce),
with its pinned Lean toolchain and dependency manifest. The accompanying
Lean bridge records the machine bound before the final qualitative estimate
in the paper. The arithmetic analysis below is in ordinary mathematics.

Use `FactoringMachine` and `FactorsWithin` from `FactoringAux/Definitions.lean`.
The former is Mathlib's `TM2ComputableInTime encodeNat encodeNat Nat.minFac`
via the function `factor`. The latter includes finite stack alphabets and
a bound on the machine's length-indexed time function for every length.
These are the same definitions as in the audited statement.

Let \(Z(n)=\texttt{Zu}(n)\), the explicit exponent function from
`FactoringAux/UniExp.lean`, defined by
\[
 Z(n)=z_T(\ell,n)+z_C(\ell,n)+z_P(\ell,n),\qquad \ell=\texttt{ellOf}(n).
\]
Use the value bound \(V(n)=2^{16Z(n)+127}\). The bridge's `explicitUniReq`
instantiates all five fields of `UniReq`.

- `mainReq_of` combines the top exponent estimate and `deepE_chainMax`
  for the descending chain at modulus bounded by the source's `mbn`.
  Its conclusion embeds into the larger \(V\) by `MainReq.mono`.
- `NPof_le` bounds the number of path indices by a power with exponent
  \(\ell G^4\) and base \(W+1\), with \(G,W\) defined below. The first
  summand of \(z_P\) pays the base-two logarithm of this bound. The terms
  for \(n+\ell+64\) and `lvlV` also appear in \(z_P\).
- \(K_{\ell+1}^{40}=9^{40}(K_\ell^{40})^{16}\), where
  \(K_d=\texttt{Kb}(48,d)\). The term for \(K_\ell^{40}\) in \(z_P\)
  and \(9^{40}\le 2^{127}\) pay for the search's next threshold.

By `uniC_cost` in `UniCost.lean`, the fixed counting command `uniC UP`
has cost at most \(B(n)=c(V(n)+1)^E\) for fixed natural constants \(c,E\)
whenever its input is a bit array and its query index is below the input
length. The bridge uses `uniC_keeps`, `uniC_le_one`, and `uniC_val` to
establish its `CSpec`, including the value of the count test for valid
queries. The driver correctness `drvC_spec` then builds the
input-to-smallest-factor program and gives its cost bound
\(D(n)=200(n+1)^3(B(n)+1)\). The driver includes the small-input cases.
The fixed compilation `timeComp_wrapFn` bounds the resulting program's
time by \(S(n)=Q(n+k_0+D(n)+1)^2\). The simulation
`Sim.factoringInTime_of_timeComp` produces one finite-alphabet Mathlib
TM2 with \(M.\mathrm{time}(n)\le c'(S(n)+n+1)^3\). The constants
\(Q,k_0,c'\) come from these fixed transformations.

These are the cost and correctness lemmas used by the original uniform
proof in `UniGlue.lean` and `UniFinal.lean`. The hypotheses on \(V\) are
for the fixed command including setup, modular counting, and parameter
selection. The quantities \(V\) and \(Z\) serve as bounds in the proof.
The program calculates its parameters by `setup UP` with the `ellE`
iterator described and verified in `UniParams.lean`. The verified cost
bound and the two explicit simulations cover arithmetic, storage and output
costs in the fixed model. The bridge combines them into
\[
 M.\mathrm{time}(n)\le A(n+1)^{18}2^{96E\,Z(n)}
\]
for a fixed \(A\). Indeed \(B(n)+1=O(2^{16E Z(n)})\), and the quadratic
compiler bound followed by the cubic TM2 simulation takes the sixth
power of \(O((n+1)^3\,2^{16E Z(n)})\).

## Growth of the parameter sequence

Take lengths large enough that \(\ell\ge1\), which holds as soon as
\(n\ge K_1^{40}\) by `le_ellOf`. By `good_ellOf` in `UniExp.lean`,
the actual parameter choice satisfies \(P^{40}\le n<K_{\ell+1}^{40}\),
where \(P=K_\ell\). The recurrence `Kb_succ` gives \(K_0=48\) and
\(K_{d+1}=9K_d^{16}\). Consequently
\[
 \log_2 K_d =
  16^d\log_2 48+\tfrac{16^d-1}{15}\log_2 9.
\]
Thus \(\log_2 n=\Theta(16^\ell)\) uniformly over each full interval
\([K_\ell^{40},K_{\ell+1}^{40})\), and
\[
 q^\ell=(16^\ell)^{-\alpha}=\Theta((\log_2 n)^{-\alpha}).
\]
We also have \(P\ge n^{1/700}\) by `good_facts` using the upper endpoint
and \(P\le n^{1/40}\) by the lower endpoint.

## Top and polynomial terms

Set \(U=2^{\texttt{sOf}(n)}\) and \(G=\texttt{Gs}(48,\ell)=3P^8\).
The source's `S_le_n` gives \(U^4\le4n+4\). By `eTop_split`, the
top exponent is at most
\[
 2160U^4/P + 1662GU^3+
    e_{\rm poly,T}(P,G,\texttt{sOf}(n),n,\texttt{mbn}(48,\ell,n)).
\]
Division is rounded down in the source. The explicit expression for
\(e_{\rm poly,T}\) is bounded by \(801P^{10}\), as shown using `good_logs`
in the proof term supplied to `small_poly` in `small_f3`. The three terms
are \(O(n^{1-1/700})\), \(O(n^{3/4+8/40})\), and \(O(n^{10/40})\),
respectively. Likewise the inequality supplied to `small_poly` in
`small_zP` gives \(z_P(\ell,n)\le36000P^{38}=O(n^{38/40})\).
Each of these bounds is \(o(nq^\ell)\).

## The chain

Let \(L_\ell=\texttt{Ltop}(P,G,\texttt{sOf}(n))\) and, for
\(0\le d<\ell\), put \(G_d=3K_d^8\) and
\(L_d=\texttt{Lnext}(K_d,G_d,L_{d+1})\).
Write \(N_d=K_d^2 L_d\). Because \(K_{d+1}=G_d^2\), the bit measure
of the input clique to level \(d\) is \(N_{d+1}=G_d^4 L_{d+1}\).
The starting inequality `chain_hyp1` in `EngineCostFinal.lean`
gives \(N_\ell\le N_t\), where \(N_t=720U^4+306GU^3=O(n)\).
It does this by bounding \(N_\ell+2\ell G^4\) by
\(W=\texttt{Wn}(48,\ell,n)=N_t+2\ell G^4\).

The recursive width estimate `N_next` in `EngineRate.lean` states
\[
 12K_d N_d\le (11K_d+24)N_{d+1}+24K_dG_d^4.
\]
This follows by applying the inequalities for division rounded down
to the source formulas for the two width bounds. Explicitly,
\(A=\texttt{Umax}(G_d,L_{d+1})\) satisfies
\(12A\le 12G_d^3L_{d+1}+11G_d^4L_{d+1}+24G_d^4\), and
\(K_d^3 L_d\le K_d A + G_d^4 L_{d+1}\).
Multiply the latter by 12 and use \(K_d\le G_d\) to bound the
term \(K_d G_d^3 L_{d+1}\) by \(G_d^4L_{d+1}\).
After division by \(12K_d\),
\[
 N_d \le a_d N_{d+1}+2G_d^4,\qquad a_d=q+2/K_d.
\]

As \(K_{d+1}=9K_d^{16}\ge 2K_d\), \(K_j\ge48\cdot 2^j\).
For every \(0\le d\le r\le\ell\), the product of the contraction
factors satisfies the uniform estimate
\[
 \prod_{j=d}^{r-1} a_j \le
 q^{r-d}\exp\!\left(\frac{2}{q}\sum_{j=d}^{r-1}\frac1{K_j}\right)
 \le H q^{r-d},\qquad H=\exp(1/(12q)).
\]
Here \(\exp\) denotes the natural exponential. The sum bound is
\(\sum_{j\ge0}2^{-j}/48=1/24\) and the inequality uses \(1+x\le e^x\).
For the additive terms, all \(a_j\le 23/24\) and \(G_j\le G\)
when \(j\le\ell\). Unrolling the recurrence, using a geometric sum for
the additive terms, gives for every \(d\le\ell\)
\[
 N_d \le Hq^{\ell-d}N_t+48G^4.
\]

We also have \(N_d\le N_t+2(\ell-d)G^4\le W\) from the same
recurrence using \(a_j\le1\). The condition \(L_{d+1}\le W\)
follows from \(L_{d+1}\le N_{d+1}\le W\).
The estimate `eLev_le` in `EngineCostRate.lean` with
\(W'=\max(N_d,N_{d+1})\) bounds the level exponent by
\[
 \left\lfloor 14W'/K_d\right\rfloor
 +7+ e_{\rm poly,L}(K_d,G_d,L_{d+1},\texttt{mbn}).
\]
We have \(W'\le N_{d+1}+2G^4\) by the recurrence.
Also \(K_d\ge48q^{-d}\) from \(K_{d+1}\ge2K_d\ge K_d/q\).
It follows for every \(d<\ell\) that
\[
 W'/K_d\le \frac{H q^{\ell-1}N_t}{48}
           +\frac{50G^4}{48}=O(nq^\ell+P^{36}).
\]
Here \(G^4\le P^{36}\) by `good_bounds`. For the polynomial part,
`ePolyL_mono` with \(K_d,G_d\le G\) and \(L_{d+1}\le W\) gives the
upper bound \((G^4+9)(1+\lfloor\log_2(W+\texttt{mbn}+2G+64)\rfloor)\).
This is \(O(P^{37})\) by `good_logs` and `good_bounds`.

The bottom exponent `eBr` in `EngineCostReq.lean` is
\(N_0+2(1+\lfloor\log_2(\texttt{mbn}+48+64)\rfloor)\).
By the estimate on \(N_0\) and `good_logs` it is
\(O(nq^\ell+P^{36}+P)\). Thus the bottom and every level have exponent
\(O(nq^\ell)\), uniformly in height, since \(P^{37}\le n^{37/40}\).
The recursion defining `chainMax` therefore gives \(z_C(\ell,n)=O(nq^\ell)\).
This maximum controls the value magnitudes in the source cost analysis.
The work of traversing the chain is included in `uniC_cost`.

## Conclusion

Adding the three exponent bounds yields \(Z(n)=O(nq^\ell)\).
The polynomial machine overhead contributes \(O(\log_2 n)\) to
the exponent, which is \(o(nq^\ell)\). Hence there exist a real
\(C>0\) and an integer \(n_0\ge2\) such that the same fixed TM2 machine
has \(T_M(n)\le 2^{Cn/(\log_2 n)^\alpha}\) for every \(n\ge n_0\).
Shorter lengths are covered by machine correctness and the all-length
bridge bound. This explicit rate refines the qualitative guarantee in B0.

Since \(12^{32}>16\cdot11^{32}\) by integer multiplication, \(\alpha>1/32\).
For every fixed \(C\) in the proved guarantee,
\(C/(\log_2 n)^{\alpha-1/32}\) tends to zero. The exponent of the proved
bound is therefore at most \(n/(\log_2 n)^{1/32}\) for all sufficiently
large \(n\). This proves the declared rational envelope with coefficient
one. Dividing either exponent by \(n\) gives a limit of zero and the
coarse outer bound \(O(2^n)\) follows as well.
