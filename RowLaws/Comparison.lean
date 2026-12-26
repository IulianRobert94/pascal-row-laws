/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import RowLaws.Moment

/-!
Comparison with the complete-period variance, with the endpoint correction
kept throughout. All statistics in this file are finite.
-/

open Finset
namespace RowLaws
noncomputable section

def intensity (n i : ℕ) : ℝ := 3 * u n (2^i) * (1 - u n (2^i))

def scale (n L : ℕ) : ℝ := ∑ i ∈ range L, intensity n (i+1)

def mass (n L : ℕ) : ℝ := ∑ i ∈ range L, energy n (period i)

def rowMoment (n L : ℕ) : ℝ := (∑ k ∈ range (n+1), (deviation n L k)^2) / ((n : ℝ)+1)

private def remainder (n L : ℕ) : ℝ :=
    (∑ k ∈ range (n+1), (rowSum n L k)^2) +
      ((n : ℝ)+1) * (2 * mass n L / 2^L - scale n L)

variable {n L : ℕ}

theorem mass_bounds (n L : ℕ) : 0 ≤ mass n L ∧ mass n L ≤ (2^L-1)/2 := by
  unfold mass
  refine ⟨sum_nonneg fun i _ ↦ (energy_bounds n (period_pos i)).1, ?_⟩
  apply le_trans (sum_le_sum (s := range L) fun i _ ↦ (energy_bounds n (period_pos i)).2)
  simp only [div_eq_mul_inv, ← sum_mul, period_sum]
  linarith

theorem rowSum_total (n L : ℕ) :
    ∑ k ∈ range (n+1), rowSum n L k = -mass n L := by
  unfold rowSum mass
  rw [sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ centered_row_sum n (period_pos i)

private theorem row_cross (n L : ℕ) :
    ∑ k ∈ range (n+1), rowSum n L k * centered n (period L) k =
     mass n L * (((n / period L : ℕ) : ℝ) + 1 - u n (period L)) := by
  simp only [rowSum, sum_mul, mass]
  rw [sum_comm]
  exact sum_congr rfl fun i hi ↦ joint_row n (period_pos i) (period_pos L)
    (pow_dvd_pow _ (Nat.succ_le_succ (mem_range.mp hi).le))

private theorem remainder_step (n L : ℕ) :
    remainder n (L+1) = remainder n L +
      (2 * mass n L + energy n (period L)) * (1 - 2 * u n (period L)) := by
  have sqe (k : ℕ) : (rowSum n (L+1) k)^2 =
      (rowSum n L k)^2 + 2 * (rowSum n L k * centered n (period L) k) +
      (centered n (period L) k * centered n (period L) k) := by
    unfold rowSum
    rw [sum_range_succ]
    ring
  have m : mass n (L+1) = mass n L + energy n (period L) := by
    unfold mass
    rw [sum_range_succ]
  have s : scale n (L+1) = scale n L + 3 * energy n (period L) / 2^(L+1) := by
    unfold scale
    rw [sum_range_succ, energy, intensity, period]
    push_cast
    field_simp
  have h : ((n / period L : ℕ) : ℝ) = ((n : ℝ)+1) / 2^(L+1) - u n (period L) := by
    have d : (n % period L : ℝ) + (period L : ℝ) * ((n / period L : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n (period L)
    have e : (period L : ℝ) = 2^(L+1) := by simp [period]
    unfold u cut
    rw [Nat.cast_add, Nat.cast_one, ← e, ← sub_div, eq_div_iff (by exact_mod_cast period_pos L :
      0 < (period L : ℝ)).ne']
    linarith
  unfold remainder
  simp only [sqe, sum_add_distrib, ← mul_sum]
  rw [row_cross, joint_row n (period_pos L) (period_pos L) dvd_rfl, m, s, h, pow_succ]
  field_simp
  ring

private theorem remainder_bound (n L : ℕ) : |remainder n L| ≤ 3/2 * (2^L-1) := by
  induction L with
  | zero => simp [remainder, mass, scale, rowSum]
  | succ L ih =>
    rw [remainder_step]
    apply (abs_add_le ..).trans
    have e := energy_bounds n (period_pos L)
    have m := mass_bounds n L
    have hu := u_bounds n (period_pos L)
    have a : |1 - 2 * u n (period L)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * mass n L + energy n (period L))]
    have b := mul_le_mul_of_nonneg_left a
      (by linarith : 0 ≤ 2 * mass n L + energy n (period L))
    have c : (period L : ℝ) = 2^L*2 := by simp [period, pow_succ]
    rw [pow_succ]
    linarith

/-- The measured second moment is uniformly close to a sum of digit statistics. -/
theorem rowMoment_comparison (low : 2^L ≤ n) (high : n < 2^(L+1)) :
    |rowMoment n L - scale n L| ≤ 7/2 := by
  have e := Nat.log_eq_of_pow_le_of_lt_pow low high
  have h : ∑ k ∈ range (n+1), (deviation n L k)^2 =
       ∑ k ∈ range (n+1), ((rowSum n L k)^2 + 2 * shift n L * rowSum n L k + (shift n L)^2) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [centered_identity (Nat.le_of_lt_succ (mem_range.mp hk)) e]
    ring
  have c : (2 : ℝ)^L ≤ n := by exact_mod_cast low
  obtain ⟨hl,hu⟩ := shift_bounds low high
  obtain ⟨a,b⟩ := mass_bounds n L
  have le : 2 * mass n L / 2^L ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have ge : 0 ≤ 2 * mass n L / 2^L := by positivity
  have hh : 0 ≤ shift n L * mass n L := mul_nonneg hl a
  have hm : shift n L * mass n L ≤ mass n L := mul_le_of_le_one_left a hu
  have hp : 0 < (n : ℝ)+1 := by positivity
  have h1 := mul_le_mul_of_nonneg_left le hp.le
  have h2 := mul_nonneg hp.le ge
  have h3 := mul_le_mul_of_nonneg_left (show (shift n L)^2 ≤ 1 by nlinarith) hp.le
  have h4 := mul_nonneg hp.le (sq_nonneg (shift n L))
  have er := abs_le.mp (remainder_bound n L)
  unfold remainder at er
  unfold rowMoment
  rw [h, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, rowSum_total, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith

end
end RowLaws
