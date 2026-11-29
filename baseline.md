# Fixed literature baseline B0

This challenge fixes Theorem 1 of Isaac Rudich and Louis-Martin Rousseau,
“Deterministic Factoring in Time N^{o(1)}”, paper version 2610.00600v1.
The registry is PALOMAR-2026-10-28-000015 version 1. The source is
IsaacRudich/SubexponentialDeterministicFactoring at commit
5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce. These versions never move with submissions.

B0 is the following admitted literature premise for challenge review:
There exists ONE Mathlib FactoringMachine M (TM2ComputableInTime encodeNat
encodeNat Nat.minFac), with every stack alphabet finite, such that for every
integer k >= 1 there exists an integer C_k >= 1 with, for every n >= 0,
M.time(n) <= C_k * 2^{floor(n/k)}. This computes Nat.minFac on every natural
input N with input length n = length(Computability.encodeNat N), including
Nat.minFac(0) = 2 and Nat.minFac(1) = 1.

Equivalently, the one machine has worst-case time 2^{o(n)}. This is a
qualitative guarantee, not the explicit function 2^n, n/log n, or any other
selected rate. It does not imply O(2^{n/log log n}) or 2^{O(n/sqrt(log n))}.
The paper's square-root-log conjecture is not a premise.

Source URLs:
- https://hexagonmath.org/pdf/2610.00600v1
- https://palomar-registry.org/entry?id=PALOMAR-2026-10-28-000015&version=1
- https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce

The protected sources directory records the statement and registry metadata.
Challenge.lean is a statement-for-audit containing a `sorry`; it is NOT the
proof. The registry reports verification of Solution.lean and the named
theorem Factoring.subexponentialRate using Lean 4.35.0 and independent kernels.
The organizer checked the pinned statement bytes against the registry hash,
but has not independently rebuilt the complete Lean development. B0 is an
explicitly admitted literature theorem here, not a new LLM or kernel check.
Submissions may use only its exact statement, never unexamined intermediate
lemmas or a conjecture from the source.
