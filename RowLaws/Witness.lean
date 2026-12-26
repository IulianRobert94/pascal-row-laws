/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import RowLaws.Typical
import Mathlib.Data.Int.GCD

/-! Witnesses attaining the upper coefficient 2/3 up to a bounded error. -/

open Finset
namespace RowLaws
noncomputable section

variable {n L i : ℕ}

private theorem third_step (i : ℕ) (h : 3*(n+1) % period i = 1) :
    2/3 - 1/(period i : ℝ) ≤ intensity n (i+1) := by
  let m := period i
  let r := n%m+1
  have hm : 0 < m := period_pos i
  have hr : r ≤ m := Nat.mod_lt n hm
  have eq : 3*r % m = 1 := by
    change 3 * (n % m + 1) % m = 1
    change 3 * (n+1) % m = 1 at h
    rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
    exact h
  have hd := Nat.mod_add_div (3*r) m
  rw [eq] at hd
  have hr' : r < m := lt_of_le_of_ne hr (by
    intro e
    rw [e, Nat.mul_mod_left] at eq
    omega)
  have v : 3*r/m < 3 := Nat.div_lt_of_lt_mul (by omega)
  have w : 0 < 3*r/m := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, mul_zero] at hd
    omega
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : (1:ℝ) ≤ m := by exact_mod_cast hm
  change 2/3 - 1/(m : ℝ) ≤ 3 * ((r : ℝ)/m) * (1-(r : ℝ)/m)
  rcases (show 3*r/m=1 ∨ 3*r/m=2 by omega) with hv | hv
  · rw [hv, mul_one] at hd
    have e : 1 + (m : ℝ) = 3*r := by exact_mod_cast hd
    rw [show (r:ℝ) = (1 + m) / 3 by linarith]
    field_simp
    linarith
  · rw [hv] at hd
    have e : 1 + (m : ℝ)*2 = 3*r := by exact_mod_cast hd
    rw [show (r:ℝ) = (1 + m*2) / 3 by linarith]
    field_simp
    linarith

private theorem scale_third (h : 3*(n+1) % 2^L = 1) :
    2 * (L : ℝ)/3 - (1-1/2^L) ≤ scale n L := by
  have f (i : ℕ) (hi : i ∈ range L) :
      2/3 - 1/(period i : ℝ) ≤ intensity n (i+1) := by
    apply third_step
    have d : period i ∣ 2^L := pow_dvd_pow _ (mem_range.mp hi)
    have p : 1 < period i := by
      unfold period
      rw [pow_succ]
      have : 0 < (2:ℕ)^i := by positivity
      omega
    rw [← Nat.mod_mod_of_dvd _ d, h, Nat.mod_eq_of_lt p]
  have g (a : ℕ) : ∑ i ∈ range a, 1/(period i : ℝ) = 1-1/2^a := by
    induction a with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, period]
      push_cast
      rw [pow_succ]
      field_simp
      ring
  unfold scale
  have e := sum_le_sum f
  rw [sum_sub_distrib, g, sum_const, card_range, nsmul_eq_mul] at e
  linarith

theorem rowMoment_witness (L : ℕ) (hL : 0 < L) :
    ∃ n ∈ Ico (2^L) (2^(L+1)), 2 * (L : ℝ) / 3 - 9/2 ≤ rowMoment n L := by
  have hc : Nat.Coprime 3 (2^L) := (show Nat.Coprime 3 2 by decide).pow_right L
  have hp : 1 < (2:ℕ)^L := one_lt_pow₀ (by decide) hL.ne'
  obtain ⟨m, hm, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp
  have h : m ≠ 0 := by intro a; simp [a] at he
  let n := 2^L+(m-1)
  have hl : 2^L ≤ n := Nat.le_add_right ..
  have hu : n < 2^(L+1) := by rw [pow_succ]; unfold n; omega
  refine ⟨n, mem_Ico.mpr ⟨hl,hu⟩, ?_⟩
  have h' : 3*(n+1) % 2^L = 1 := by
    rw [show n+1=m+2^L by unfold n; omega, Nat.mul_mod, Nat.add_mod_right, Nat.mod_eq_of_lt hm,
        ← Nat.mod_eq_of_lt hm, ← Nat.mul_mod]
    exact he
  have p : 0 ≤ (1:ℝ)/2^L := by positivity
  linarith [(abs_le.mp (rowMoment_comparison hl hu)).1, scale_third h']

end
end RowLaws
