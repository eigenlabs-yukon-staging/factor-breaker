# Pinned source and Lean check

The source checkout was IsaacRudich/SubexponentialDeterministicFactoring
at commit `5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce`. Its audited
`Challenge.lean` has SHA-256
`c3adce9c7a04732442b615e69b3d33960ebc61dcacc5d281797c303d266ae12b`,
matching the benchmark pin. This is the statement file. The build target
was `Solution`, and the bridge imports the implementation module
`FactoringAux.UniMain`. The source's Mathlib lock is
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The Lean 4.35.0 Linux
x86-64 release used for the check reports commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

In a checkout of the pinned source, with the pinned toolchain on PATH,
the following commands reproduce the local check. Replace the file
argument to `cp` with the candidate's bridge file.

```sh
git rev-parse HEAD
sha256sum Challenge.lean
lean --version
lake exe cache get
lake build Solution
cp /path/to/submission/RateBridge.lean RateBridge.lean
lake env lean --trust=0 RateBridge.lean
```

The source build used cached Mathlib dependencies and compiled the
upstream factoring implementation. It reported the following result.

```text
✔ [1945/1947] Built Factoring_aux (837ms)
ℹ [1946/1947] Built Solution (838ms)
info: Solution.lean:30:0: 'Factoring.subexponentialRate' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (1947 jobs).
```

The bridge file checked locally has SHA-256 `3baabe215c3bb60986bab2b4ba01c887826568ad20e40fbe08956b59674709ea`.
The check used `--trust=0` to type check imported modules and printed
the following transitive axiom set for the all-length machine theorem.

```text
'Factoring.Aux.explicitMachine' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The bridge verifies the machine construction, its finite alphabets,
and the time estimate as a function of the explicit source exponent
`Zu`. The derivation of the asymptotic bound for that exponent is in
`proof.md`. The prior qualitative theorem alone is insufficient for that
derivation.

## Pinned interfaces used in the proof

These are the kernel-elaborated signatures printed by `#check` and
`#print` after importing `FactoringAux.UniMain`. The first four
theorems are the cost and correctness interfaces used by the bridge.
In the first theorem, `UniReq` packages the value bounds that the bridge
discharges. The command cost includes setup and the query loop, and the
last two interfaces charge the intermediate program and the TM2 steps.
In the last definition, the abbreviation `FactoringMachine` uses
`TM2ComputableInTime encodeNat encodeNat factor` with
`factor := Nat.minFac`.

```lean
Factoring.Aux.uniC_cost :
  ∃ c E,
    ∀ (V : ℕ) (st : St),
      st.sc 2 < st.sc 0 → (∀ (j : ℕ), st.ar 1 j ≤ 1) → UniReq V (st.sc 0) → ((uniC UP).run st).2 ≤ c * (V + 1) ^ E
Factoring.Aux.drvC_spec (c : Cmd) (B : ℕ → ℕ) (hc : CSpec c B) :
  (∀ (N : ℕ), outOf ((srcOut (drvC c) (encodeNat N)).ar 2) = encodeNat N.minFac) ∧
    ∀ (xs : List Bool), srcCost (drvC c) xs ≤ 200 * (xs.length + 1) ^ 3 * (B xs.length + 1)
Factoring.Aux.timeComp_wrapFn (s : Cmd) (out : ℕ) (g : List Bool → List Bool) (S : List Bool → ℕ)
  (hg : ∀ (xs : List Bool), outOf ((srcOut s xs).ar out) = g xs) (hS : ∀ (xs : List Bool), srcCost s xs ≤ S xs) :
  ∃ Q k, TimeComp (wrapFn s out) g fun xs => Q * (xs.length + k + S xs + 1) ^ 2
Factoring.Aux.Sim.factoringInTime_of_timeComp (P : Program) (g : List Bool → List Bool) (S : List Bool → ℕ)
  (hP : TimeComp P g S) (hg : ∀ (N : ℕ), g (encodeNat N) = encodeNat N.minFac) (T : ℕ → ℕ)
  (hT : ∀ (N : ℕ), S (encodeNat N) ≤ T (encodeNat N).length) : ∃ c, FactoringInTime fun n => c * (T n + n + 1) ^ 3
Factoring.Aux.N_next (K G lam : ℕ) (hGK : K ≤ G) :
  12 * K * (K ^ 2 * Lnext K G lam) ≤ (11 * K + 24) * (G ^ 4 * lam) + 24 * K * G ^ 4
Factoring.Aux.eLev_le (K0 K G lam mb W : ℕ) (hK0 : 1 ≤ K0) (hK : K0 ≤ K) (hKG : K ≤ G) (hN : G * G * (G * G) * lam ≤ W)
  (hN' : K ^ 2 * Lnext K G lam ≤ W) : eLev K G lam mb ≤ 14 * W / K0 + 7 + ePolyL K G lam mb
Factoring.Aux.ePolyL_mono {K G lam mb W Gm : ℕ} (hK : K ≤ Gm) (hG : G ≤ Gm) (hl : lam ≤ W) :
  ePolyL K G lam mb ≤ (Gm * Gm * (Gm * Gm) + 9) * (Nat.log 2 (W + mb + Gm + Gm + 64) + 1)
Factoring.Aux.good_ellOf {n : ℕ} (h : 1 ≤ ellOf n) : UGood (ellOf n) n
Factoring.Aux.good_facts {ℓ n : ℕ} (h : UGood ℓ n) :
  48 ≤ Kb K0u ℓ ∧ ℓ ≤ Kb K0u ℓ ∧ 1 ≤ n ∧ n ≤ Kb K0u ℓ ^ 700 ∧ (2 ^ sOf n) ^ 4 ≤ Kb K0u ℓ ^ 701
Factoring.Aux.good_bounds {ℓ n : ℕ} (h : UGood ℓ n) :
  Gs K0u ℓ ≤ Kb K0u ℓ ^ 9 ∧
    Gm4 K0u ℓ ≤ Kb K0u ℓ ^ 36 ∧
      ℓ * Gm4 K0u ℓ ≤ Kb K0u ℓ ^ 37 ∧
        mbn K0u ℓ n ≤ Kb K0u ℓ ^ 778 ∧ Wn K0u ℓ n + 1 ≤ Kb K0u ℓ ^ 740 ∧ mulNodes (sOf n) ≤ Kb K0u ℓ ^ 702
Factoring.Aux.good_logs {ℓ n : ℕ} (h : UGood ℓ n) :
  Nat.log 2 (mbn K0u ℓ n) + 1 ≤ 801 * Kb K0u ℓ ∧
    Nat.log 2 (Wn K0u ℓ n + 1) + 1 ≤ 801 * Kb K0u ℓ ∧
      Nat.log 2 (n + ℓ + 64) + 1 ≤ 801 * Kb K0u ℓ ∧
        Nat.log 2 (mbn K0u ℓ n + 16 * n + Kb K0u ℓ + Gs K0u ℓ + mulNodes (sOf n) + 64) + 1 ≤ 801 * Kb K0u ℓ ∧
          Nat.log 2 (Wn K0u ℓ n + mbn K0u ℓ n + Gs K0u ℓ + Gs K0u ℓ + 64) + 1 ≤ 801 * Kb K0u ℓ ∧
            Nat.log 2 (mbn K0u ℓ n + K0u + 64) + 1 ≤ 801 * Kb K0u ℓ ∧ Nat.log 2 (Kb K0u ℓ + 2) + 1 ≤ 801 * Kb K0u ℓ
Factoring.Aux.Kb_succ (K0 d : ℕ) : Kb K0 (d + 1) = 9 * Kb K0 d ^ 16
Factoring.Aux.eTop_split (ℓ n mb : ℕ) :
  eTop K0u ℓ n mb ≤
    2160 * (2 ^ sOf n) ^ 4 / Kb K0u ℓ +
      (1662 * (Gs K0u ℓ * (2 ^ sOf n) ^ 3) + ePolyT (Kb K0u ℓ) (Gs K0u ℓ) (sOf n) n mb)
Factoring.Aux.chain_hyp1 {K0 : ℕ} (ℓ : ℕ) (hK : 48 ≤ K0) (n : ℕ) :
  Kb K0 ℓ ^ 2 * Ltop (Kb K0 ℓ) (Gs K0 ℓ) (sOf n) + 2 * ℓ * Gm4 K0 ℓ ≤ Wn K0 ℓ n
def Factoring.Aux.Zu : ℕ → ℕ :=
fun n => Zof (ellOf n) n
def Factoring.FactorsWithin : FactoringMachine → (ℕ → ℕ) → Prop :=
fun M T => M.FiniteAlphabets ∧ ∀ (n : ℕ), M.time n ≤ T n
```

The equations of `chainMax` in `UniExpChain.lean` expose how the
per-level terms enter the bound. The recursive branch takes a maximum.

```lean
def chainMax (mb K0 : ℕ) : ℕ → ℕ → ℕ
  | 0, L => eBr (Kb K0 0) L mb
  | d + 1, L => max
      (eLev (Kb K0 d) (Gs K0 d) L mb)
      (chainMax mb K0 d (Lnext (Kb K0 d) (Gs K0 d) L))
```

The width estimate `N_next` is reproduced algebraically in the chain
section of `proof.md`. The input length estimates use `UGood`, defined
by `1 ≤ ℓ ∧ Kb K0u ℓ ^ 40 ≤ n ∧ n < Kb K0u (ℓ + 1) ^ 40`.
For the two bounds written as proof terms passed to `small_poly` in the
source, the top logarithmic term is
`(Gs K0u ℓ + 4) * (Nat.log 2 (mb + 16*n + Kb K0u ℓ + Gs K0u ℓ + mulNodes (sOf n) + 64) + 1)`.
In `UGood`, its first factor is at most `P^9` because
`Gs K0u ℓ = 3*P^8` and `P ≥ 48`. Its second is at most `801*P`
by `good_logs` for `mb = mbn K0u ℓ n`. The five summands of
`zP` are bounded using `good_bounds` and `good_logs`. The leading
path term is at most `P^37 * (801*P)`. The three logarithmic terms
are at most `(1+1+40)*801*P`, and the last term is at most
`P^9 * (801*P)` since `3*P^8+50 ≤ P^9`. Together these are at
most `44*801*P^38 ≤ 36000*P^38`.
