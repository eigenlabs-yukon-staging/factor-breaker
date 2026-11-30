/-
Adapted from the assembly in FactoringAux/UniExp.lean, UniMain.lean,
UniGlue.lean and UniFinal.lean by Isaac Rudich and Louis-Martin Rousseau.
Upstream revision 5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce.
Licensed under the Apache License, Version 2.0. See SOURCE-LICENSE.txt.

This bridge retains the explicit exponent witness and bounds the compiled
machine's time directly before taking an asymptotic estimate.
-/
import FactoringAux.UniMain

namespace Factoring.Aux
open Factoring.Aux.Copied Factoring.Aux.Copied.PLib Computability

/-- Retain the explicit value witness used in uni_exp and uniReq_exp. -/
theorem explicitUniReq (n : ℕ) : UniReq (2 ^ (16 * Zu n + 127)) n := by
  let l := ellOf n
  let P := Kb K0u l
  have hT : zT l n ≤ Zu n := by unfold Zu Zof; dsimp [l]; omega
  have hC : zC l n ≤ Zu n := by unfold Zu Zof; dsimp [l]; omega
  have hP : zP l n ≤ Zu n := by unfold Zu Zof; dsimp [l]; omega
  have hD := deepE_chainMax (mbn K0u l n) K0u (Zu n) l
    (Ltop P (Gs K0u l) (sOf n)) hC
  have hmain : MainReq (2 ^ Zu n) K0u l n := mainReq_of (by norm_num) hT hD le_rfl
  have hmono : 2 ^ Zu n ≤ 2 ^ (16 * Zu n + 127) := two_pow_le (by omega)
  have hNP : NPof K0u l (Ltop P (Gs K0u l) (sOf n)) ≤ 2 ^ Zu n := by
    refine le_trans (NPof_le K0u (Wn K0u l n) (Gs K0u l) (le_refl _) l _
      (Kb_le_Gs (K0 := K0u) l (by norm_num)) (chain_hyp1 (K0 := K0u) l (by norm_num) n)) ?_
    refine le_trans (pow_le_two_pow_log _ _) (two_pow_le ?_)
    unfold zP at hP
    change l * Gm4 K0u l * (Nat.log 2 (Wn K0u l n + 1) + 1) ≤ Zu n
    omega
  have hL : n + l + 64 ≤ 2 ^ Zu n := by
    unfold zP at hP
    exact le_trans (le_two_pow_log _).le (two_pow_le (by omega))
  have hK : P ^ 40 ≤ 2 ^ Zu n := by
    unfold zP at hP
    refine le_trans (pow_le_two_pow_log _ _) (two_pow_le ?_)
    dsimp [P]
    omega
  have hS : lvlV P ≤ 2 ^ Zu n := by
    unfold zP at hP
    refine le_trans (pow_le_two_pow_log _ _) (two_pow_le ?_)
    dsimp [P]
    omega
  refine ⟨hmain.mono hmono, le_trans hNP hmono, le_trans hS hmono,
    le_trans hL hmono, ?_⟩
  change Kb K0u (l + 1) ^ 40 ≤ _
  rw [Kb_succ_pow]
  calc
    _ ≤ 2 ^ 127 * (2 ^ Zu n) ^ 16 :=
      Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hK 16)
    _ = _ := by rw [← pow_mul, ← pow_add]; ring_nf

/-- Expose the polynomial cost before the final qualitative estimate. -/
theorem explicitMachine :
    ∃ (M : FactoringMachine) (a b : ℕ),
      FactorsWithin M (fun n => a * (n + 1) ^ 18 * 2 ^ (b * Zu n)) := by
  obtain ⟨c, E, hc⟩ := uniC_cost
  let V (n : ℕ) := 2 ^ (16 * Zu n + 127)
  let B (n : ℕ) := c * (V n + 1) ^ E
  have hs : CSpec (uniC UP) B := by
    refine ⟨fun st => ?_, uniC_le_one, fun st hkn hN hD _ => uniC_val st hkn hN hD,
      fun st hkn hA => hc _ st hkn hA (explicitUniReq _)⟩
    obtain ⟨h1, h2⟩ := uniC_keeps st
    exact ⟨h1 0 (by norm_num) (by simp [Uni.Wu]), h1 2 (by norm_num) (by simp [Uni.Wu]),
      h1 4 (by norm_num) (by simp [Uni.Wu]), fun a ha => h2 a (by omega)⟩
  obtain ⟨hout, hcost⟩ := drvC_spec (uniC UP) B hs
  let D (n : ℕ) := 200 * (n + 1) ^ 3 * (B n + 1)
  obtain ⟨Q, k0, hT⟩ := timeComp_wrapFn (drvC (uniC UP)) 2
    (fun xs => outOf ((srcOut (drvC (uniC UP)) xs).ar 2))
    (fun xs => D xs.length) (fun _ => rfl) hcost
  obtain ⟨cc, M, hfin, htime⟩ := Sim.factoringInTime_of_timeComp
    (wrapFn (drvC (uniC UP)) 2) _ _ hT hout
    (fun n => Q * (n + k0 + D n + 1) ^ 2) (fun N => le_rfl)
  let H := 1 + k0 + 200 * (c * 2 ^ (128 * E) + 1)
  refine ⟨M, cc * (Q * H ^ 2 + 1) ^ 3, 96 * E, hfin, fun n => ?_⟩
  refine le_trans (htime n) ?_
  let X := (n + 1) ^ 3 * 2 ^ (16 * E * Zu n)
  have hx : n + 1 ≤ X := by
    have h1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hx1 : 1 ≤ X := by omega
  have hB : B n ≤ c * 2 ^ (128 * E) * 2 ^ (16 * E * Zu n) := by
    have hv : V n + 1 ≤ 2 ^ (16 * Zu n + 128) := by
      dsimp [V]
      calc
        _ ≤ 2 ^ (16 * Zu n + 127) * 2 := by
          have := Nat.one_le_two_pow (n := 16 * Zu n + 127)
          omega
        _ = _ := (pow_succ 2 (16 * Zu n + 127)).symm
    calc
      B n ≤ c * (2 ^ (16 * Zu n + 128)) ^ E :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv E)
      _ = _ := by rw [← pow_mul, show (16 * Zu n + 128) * E = 128 * E + 16 * E * Zu n by ring, pow_add, ← mul_assoc]
  have hD : D n ≤ 200 * (c * 2 ^ (128 * E) + 1) * X := by
    dsimp [D, X]
    have h := Nat.one_le_two_pow (n := 16 * E * Zu n)
    calc
      _ ≤ 200 * (n + 1) ^ 3 * ((c * 2 ^ (128 * E) + 1) * 2 ^ (16 * E * Zu n)) :=
        Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
      _ = _ := by ring
  have hinner : n + k0 + D n + 1 ≤ H * X := by
    dsimp [H]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have := Nat.le_mul_of_pos_right k0 (by omega : 0 < X)
    omega
  have hsq : n + 1 ≤ X ^ 2 := hx.trans (by nlinarith)
  have houter : Q * (n + k0 + D n + 1) ^ 2 + n + 1 ≤ (Q * H ^ 2 + 1) * X ^ 2 := by
    have h := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hinner 2)
    rw [mul_pow, ← mul_assoc] at h
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    _ ≤ cc * ((Q * H ^ 2 + 1) * X ^ 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left houter 3)
    _ = _ := by
      rw [mul_pow, ← pow_mul]
      dsimp [X]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [show 16 * E * Zu n * (2 * 3) = 96 * E * Zu n by ring]
      ring

#print axioms explicitMachine
end Factoring.Aux
