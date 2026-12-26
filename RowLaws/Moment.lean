/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import RowLaws.Kernel

/-!
The binary carry count, its position in each row, and a uniform second moment.
-/

open Finset
namespace RowLaws
noncomputable section

def period (i : ℕ) := 2 ^ (i+1)

def rowSum (n L k : ℕ) : ℝ := ∑ i ∈ range L, centered n (period i) k

/-- The centering in Theorem 2.1 of arXiv:1710.10884v1. -/
def location (n L : ℕ) : ℝ := (L : ℝ) - (Nat.digits 2 n).sum

def deviation (n L k : ℕ) : ℝ :=
  ((n.choose k).factorization 2 : ℝ) - location n L

def shift (n L : ℕ) : ℝ := ((n : ℝ) + 1) / 2^L - 1

variable {n L k : ℕ}

lemma period_pos (i : ℕ) : 0 < period i := by unfold period; positivity

theorem shift_bounds (low : 2^L ≤ n) (high : n < 2^(L+1)) :
    0 ≤ shift n L ∧ shift n L ≤ 1 := by
  have a : (2 : ℝ)^L ≤ n := by exact_mod_cast low
  have b : (n : ℝ) + 1 ≤ 2^L * 2 := by rw [← pow_succ]; exact_mod_cast high
  unfold shift
  have h : (0 : ℝ) < 2^L := by positivity
  constructor
  · rw [sub_nonneg, le_div_iff₀ h]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h]
    linarith

private theorem carry_test (hk : k ≤ n) {m : ℕ} (hm : 0 < m) :
    m ≤ k%m + (n-k)%m ↔ ¬ k%m < cut n m := by
  have r := Nat.mod_add_mod_eq (a := k) (b := n-k) (c := m)
  rw [Nat.add_sub_of_le hk] at r
  have := Nat.mod_lt (n-k) hm
  unfold cut
  split at r <;> omega

theorem carry_sum (hk : k ≤ n) (e : Nat.log 2 n = L) :
    ((n.choose k).factorization 2 : ℝ) =
    ∑ i ∈ range L, (1 - if k % period i < cut n (period i) then (1 : ℝ) else 0) := by
  rw [Nat.factorization_choose Nat.prime_two hk (show Nat.log 2 n < L + 1 by omega),
      card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [add_comm 1 i]
  simp only [period, carry_test hk (by positivity : 0 < 2 ^ (i+1))]
  by_cases hs : k % 2^(i+1) < cut n (2^(i+1)) <;> simp [hs]

private theorem geometric (L : ℕ) :
    ∑ i ∈ range L, (1 : ℝ) / period i = 1 - 1 / 2^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, period]
    push_cast
    rw [pow_succ]
    field_simp
    ring

private theorem sum_quotients (e : Nat.log 2 n = L) :
    ∑ i ∈ range L, ((n / period i : ℕ) : ℝ) =
      (n : ℝ) - (Nat.digits 2 n).sum := by
  have h := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  rw [Nat.factorization_factorial Nat.prime_two (show Nat.log 2 n < L+1 by omega),
    sum_Ico_eq_sum_range, Nat.add_sub_cancel, show (2 : ℕ)-1=1 by rfl, one_mul] at h
  simp_rw [add_comm 1] at h
  rw [← Nat.cast_sum, ← Nat.cast_sub (Nat.digit_sum_le 2 n)]
  unfold period
  exact_mod_cast h

theorem centered_identity (hk : k ≤ n) (e : Nat.log 2 n = L) :
    deviation n L k = rowSum n L k + shift n L := by
  have h (i : ℕ) : u n (period i) = ((n : ℝ) + 1) * (1 / (period i : ℝ)) -
      ((n / period i : ℕ) : ℝ) := by
    have e' : (n % period i : ℝ) + (period i : ℝ) * ((n / period i : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n (period i)
    unfold u cut
    push_cast
    have : 0 < (period i : ℝ) := by exact_mod_cast period_pos i
    field_simp
    linarith
  unfold deviation rowSum centered location shift
  rw [carry_sum hk e]
  simp only [h, sum_sub_distrib]
  rw [← mul_sum, geometric, sum_quotients e]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

theorem rowSum_nonpos (n L : ℕ) :
    ∑ k ∈ range (n+1), rowSum n L k ≤ 0 := by
  unfold rowSum
  rw [sum_comm]
  exact sum_nonpos fun i _ ↦ by
    rw [centered_row_sum n (period_pos i)]
    exact neg_nonpos.mpr (energy_bounds n (period_pos i)).1

theorem joint_bound (n : ℕ) {i j : ℕ} (ij : i ≤ j) :
    ∑ k ∈ range (n+1), centered n (period i) k * centered n (period j) k ≤
      (period i : ℝ) / 4 * (((n / period j : ℕ) : ℝ) + 1) := by
  rw [joint_row n (period_pos i) (period_pos j) (pow_dvd_pow _ (Nat.succ_le_succ ij))]
  have hh := energy_bounds n (period_pos i)
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (u_bounds n (period_pos j)).1) hh.1)
  exact mul_le_mul_of_nonneg_right hh.2 (by positivity)

theorem period_sum (L : ℕ) : ∑ i ∈ range L, (period i : ℝ) = 2 * (2^L - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, period]
    push_cast
    ring

private theorem cross_bound (n L : ℕ) :
    ∑ k ∈ range (n+1), rowSum n L k * centered n (period L) k ≤
      ((n : ℝ) + period L) / 4 := by
  simp only [rowSum, sum_mul]
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := range L) fun i hi ↦
    joint_bound n (show i ≤ L from (mem_range.mp hi).le))
  rw [← sum_mul]
  simp only [div_eq_mul_inv, ← sum_mul, period_sum]
  have lt : 2 * ((2 : ℝ)^L - 1) ≤ period L := by
    rw [period]; push_cast; rw [pow_succ]; linarith
  have mul : (period L : ℝ) * ((n / period L : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n (period L)
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right lt
    (by norm_num : (0 : ℝ) ≤ 4)) (by positivity))
  linarith

private theorem square_bound (n L : ℕ) :
    ∑ k ∈ range (n+1), (centered n (period L) k)^2 ≤
      ((n : ℝ) + period L) / 4 := by
  have mul : (period L : ℝ) * ((n / period L : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n (period L)
  simp_rw [sq]
  apply (joint_bound n (le_refl L)).trans
  linarith

theorem rowSum_second (n L : ℕ) :
    ∑ k ∈ range (n+1), (rowSum n L k)^2 ≤
      (3 / 4 : ℝ) * (L * (n : ℝ) + 2 * (2^L - 1)) := by
  induction L with
  | zero => simp [rowSum]
  | succ L ih =>
    have h (k : ℕ) : (rowSum n (L+1) k)^2 =
        (rowSum n L k)^2 + 2 * (rowSum n L k * centered n (period L) k) +
        (centered n (period L) k)^2 := by
      unfold rowSum; rw [sum_range_succ]; ring
    simp_rw [h, sum_add_distrib, ← mul_sum, Nat.cast_succ]
    have c := cross_bound n L
    have s := square_bound n L
    have e : (period L : ℝ) = 2^(L+1) := by simp [period]
    rw [e] at c s
    rw [pow_succ] at c s ⊢
    linarith

/-- Every row has a smaller centered second moment than the proposed scaling. -/
theorem row_second_moment (low : 2^L ≤ n) (high : n < 2^(L+1)) :
    ∑ k ∈ range (n+1), (deviation n L k)^2 ≤
      ((n : ℝ)+1) * (3 * L / 4 + 5 / 2) := by
  have e := Nat.log_eq_of_pow_le_of_lt_pow low high
  have h : ∑ k ∈ range (n+1), (deviation n L k)^2 =
      ∑ k ∈ range (n+1), ((rowSum n L k)^2 + 2 * shift n L * rowSum n L k + (shift n L)^2) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [centered_identity (Nat.le_of_lt_succ (mem_range.mp hk)) e]
    ring
  obtain ⟨hl,hu⟩ := shift_bounds low high
  have s : (shift n L)^2 ≤ 1 := by nlinarith
  rw [h, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * shift n L by positivity)
    (rowSum_nonpos n L)
  have h1 := mul_le_mul_of_nonneg_left s (show 0 ≤ (n : ℝ) + 1 by positivity)
  have h2 : (2 : ℝ)^L ≤ n := by exact_mod_cast low
  linarith [rowSum_second n L, Nat.cast_nonneg (α := ℝ) L]

end
end RowLaws
