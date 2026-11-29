# Replication of the fixed baseline

Use exactly the admitted literature theorem B0 from protected baseline.md,
with its pinned source and input/model convention. Its machine M computes
Nat.minFac on every natural input with every stack alphabet finite.

For each k>=1 it has T_M(n) <= C_k 2^{floor(n/k)}. Given epsilon>0, choose
k so 1/k < epsilon/2. For all sufficiently large n, log2(max(2,C_k))/n
< epsilon/2. Hence log2(max(2,T_M(n)))/n <= epsilon, so its exponential
rate projection is zero. Choosing k=1 also gives the coarse envelope O(2^n).
Explicitly: fix epsilon>0 and k=ceil(2/epsilon)+1; there is n_epsilon with
log2(max(2,C_k)) < epsilon n/2 for all n >= n_epsilon, and for those n,
log2(max(2,T_M(n))) <= log2(max(2,C_k)) + n/k < epsilon n. Small inputs are
covered by increasing the constant. These are consequences
of B0, not an independently rebuilt Lean proof and not a newly improved rate.
No explicit quantitative rate is inferred from the little-o statement.
