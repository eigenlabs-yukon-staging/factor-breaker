# Factor Breaker

Improve the full proved deterministic worst-case running time of integer
factorization. The fixed baseline is the paper's qualitative 2^{o(n)} theorem,
with n the binary input length. Any rigorously defined stronger quantitative
rate can be submitted; there is no alpha restriction or terminal target.

Read rules.md and baseline.md first. Edit only submission/. Put your full
time expression, definitions and guarantee in bound.json and your proof in
proof.md. Run `python expressions.py --root .` to synchronize the atomic
manifest claim, then run the pinned llm-verifier's preflight.

The leaderboard displays the full reviewed time expression. The numeric
exponential-rate projection is 0 for every subexponential result and is not
a rank. Native comparison covers supported explicit envelopes only; arbitrary
expressions remain visible, with unresolved comparisons kept unresolved.
The baseline is an admitted versioned literature theorem; its full Lean
proof has not been independently rebuilt by this challenge's organizer.

<!-- llm-verifier:solver-guidance:begin -->
## Preparing a submission

Read the [solver guide](https://github.com/Layr-Labs/llm-verifier/blob/939a35dbb233c062ae514bd9abc62d3168eba1fc/docs/solving.md) and
[solver skill](https://github.com/Layr-Labs/llm-verifier/blob/939a35dbb233c062ae514bd9abc62d3168eba1fc/skills/llm-verifier-solver/SKILL.md)
from the same pinned verifier revision as this challenge.

- Use the challenge's verifier revision for `llm-verifier check --root .`.
- Run the final submission's declared computations through `intake`,
  `prepare-runtime`, and `experiments` without model credentials.
  `test-checkers` runs organizer fixtures, not your candidate's checks.
- Ask a fresh independent subagent to critique the complete final submission,
  protected rules, selected policies and evidence using the guide.
- Fix findings and rerun affected checks and review.
- Report results and omitted steps. Subagent critique is advisory;
  configured-provider review is separate. `simulate` does not judge correctness.
<!-- llm-verifier:solver-guidance:end -->
