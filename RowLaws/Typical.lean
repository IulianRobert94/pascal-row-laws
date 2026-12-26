/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import RowLaws.Comparison

/-!
A sharp upper coefficient for individual rows and a mean-square
concentration inequality over a whole dyadic block of rows.
-/

open Finset
namespace RowLaws
noncomputable section

variable {n L : ℕ}

theorem intensity_bounds (n L : ℕ) :
    0 ≤ intensity n L ∧ intensity n L ≤ 3/4 := by
  obtain ⟨hl,hu⟩ := u_bounds n (by positivity : 0 < 2^L)
  unfold intensity
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hu), by nlinarith [sq_nonneg (u n (2^L)-1/2)]⟩

private theorem scale_period (n L : ℕ) : scale (n+2^L) L = scale n L := by
  unfold scale
  refine sum_congr rfl fun i hi ↦ ?_
  have h : (n+2^L) % 2^(i+1) = n % 2^(i+1) := by
    have d : 2^(i+1) ∣ 2^L := pow_dvd_pow _ (mem_range.mp hi)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd d, Nat.add_zero, Nat.mod_mod]
  simp only [intensity, u, cut, h]

private theorem u_low (h : n < 2^L) :
    u n (2^(L+1)) = u n (2^L) / 2 := by
  have hh : n < 2^(L+1) := by rw [pow_succ]; omega
  unfold u cut
  rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt h, pow_succ]
  push_cast
  ring

private theorem u_high (h : n < 2^L) :
    u (n+2^L) (2^(L+1)) = (1 + u n (2^L)) / 2 := by
  have hh : n+2^L < 2^(L+1) := by rw [pow_succ]; omega
  unfold u cut
  rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt h, pow_succ]
  push_cast
  field_simp
  ring

private theorem energy_step (n L : ℕ) :
    2 * intensity n (L+1) + intensity n L ≤ 2 := by
  let m := n % 2^(L+1)
  have he : u n (2^(L+1)) = u m (2^(L+1)) := by simp [m, u, cut]
  have hl : u n (2^L) = u m (2^L) := by
    simp [m, u, cut, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ L))]
  have hm : m < 2^L*2 := by rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
  unfold intensity
  rw [he, hl]
  by_cases h : m < 2^L
  · rw [u_low h]
    nlinarith [sq_nonneg (u m (2^L)-2/3)]
  · let r := m-2^L
    have hr : r < 2^L := by unfold r; omega
    have eq : m=r+2^L := by unfold r; omega
    rw [eq, u_high hr]
    have h' : u (r+2^L) (2^L) = u r (2^L) := by simp [u, cut]
    rw [h']
    nlinarith [sq_nonneg (u r (2^L)-1/3)]

theorem scale_upper (n L : ℕ) :
    3 * scale n L ≤ 2 * (L : ℝ) + intensity n L := by
  induction L with
  | zero => simpa [scale] using (intensity_bounds n 0).1
  | succ L ih =>
    unfold scale at ih ⊢
    rw [sum_range_succ, Nat.cast_succ]
    linarith [energy_step n L]

theorem rowMoment_upper (low : 2^L ≤ n) (high : n < 2^(L+1)) :
    rowMoment n L ≤ 2 * (L : ℝ) / 3 + 15/4 := by
  linarith [(abs_le.mp (rowMoment_comparison low high)).2, scale_upper n L,
    (intensity_bounds n L).2]

private def fluct (n L : ℕ) := scale n L - (L : ℝ)/2

private def lastTerm (n L : ℕ) := intensity n L - 1/2

private theorem last_step (h : n < 2^L) :
    lastTerm n (L+1) + lastTerm (n+2^L) (L+1) = lastTerm n L / 2 := by
  unfold lastTerm intensity
  rw [u_low h, u_high h]
  ring

private theorem fluct_step (n L : ℕ) :
    fluct n (L+1) = fluct n L + lastTerm n (L+1) := by
  unfold fluct scale lastTerm
  rw [sum_range_succ, Nat.cast_succ]
  ring

private theorem fluct_period (n L : ℕ) : fluct (n+2^L) L = fluct n L := by
  simp only [fluct, scale_period]

private theorem half_split (L : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (2^(L+1)), f n = ∑ n ∈ range (2^L), (f n + f (n+2^L)) := by
  rw [pow_succ, mul_two, sum_range_add, sum_add_distrib]
  simp only [Nat.add_comm (2^L)]

private theorem last_square (n L : ℕ) : (lastTerm n L)^2 ≤ 1/4 := by
  have h := intensity_bounds n L
  unfold lastTerm
  nlinarith

private theorem mixed_sum (L : ℕ) :
    ∑ n ∈ range (2^L), fluct n L * lastTerm n L ≤ (2:ℝ)^L / 3 := by
  induction L with
  | zero => norm_num [fluct, scale]
  | succ L ih =>
    rw [half_split]
    have hn (n : ℕ) (h : n ∈ range (2^L)) :
        fluct n (L+1) * lastTerm n (L+1) +
        fluct (n+2^L) (L+1) * lastTerm (n+2^L) (L+1) ≤
          1/2 * (fluct n L * lastTerm n L) + 1/2 := by
      rw [fluct_step, fluct_step (n+2^L), fluct_period]
      linarith [last_square n (L+1), last_square (n+2^L) (L+1),
        congrArg (fun z : ℝ ↦ fluct n L * z) (last_step (mem_range.mp h))]
    apply le_trans (sum_le_sum hn)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, pow_succ]
    push_cast
    linarith

private theorem scale_average (L : ℕ) :
    ∑ n ∈ range (2^L), (fluct n L)^2 ≤ (2:ℝ)^L * (5/12 * L) := by
  induction L with
  | zero => norm_num [fluct, scale]
  | succ L ih =>
    rw [half_split]
    have hn (n : ℕ) (h : n ∈ range (2^L)) :
        (fluct n (L+1))^2 + (fluct (n+2^L) (L+1))^2 ≤
          2 * (fluct n L)^2 + fluct n L * lastTerm n L + 1/2 := by
      rw [fluct_step, fluct_step (n+2^L), fluct_period]
      linarith [last_square n (L+1), last_square (n+2^L) (L+1),
        congrArg (fun z : ℝ ↦ fluct n L * z) (last_step (mem_range.mp h))]
    apply le_trans (sum_le_sum hn)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, pow_succ]
    push_cast
    linarith [mixed_sum L]

/-- A dyadic mean-square concentration inequality at the corrected coefficient. -/
theorem rowMoment_concentration (L : ℕ) :
    ∑ n ∈ Ico (2^L) (2^(L+1)), (rowMoment n L - (L : ℝ)/2)^2 ≤
      (2:ℝ)^L * (5/6 * L + 49/2) := by
  rw [sum_Ico_eq_sum_range, pow_succ, mul_two, Nat.add_sub_cancel]
  have hn (n : ℕ) (h : n ∈ range (2^L)) :
      (rowMoment (2^L+n) L - (L : ℝ)/2)^2 ≤ 2 * (fluct n L)^2 + 49/2 := by
    have low : 2^L ≤ 2^L+n := Nat.le_add_right ..
    have high : 2^L+n < 2^(L+1) := by rw [pow_succ]; have := mem_range.mp h; omega
    have d := rowMoment_comparison low high
    rw [Nat.add_comm (2^L) n, scale_period] at d
    rw [Nat.add_comm (2^L) n]
    have e : (rowMoment (n+2^L) L - scale n L)^2 ≤ (7/2 : ℝ)^2 := by
      nlinarith [abs_le.mp d]
    unfold fluct
    linarith [sq_nonneg ((rowMoment (n+2^L) L - scale n L) - (scale n L - (L : ℝ)/2))]
  apply le_trans (sum_le_sum hn)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  push_cast
  linarith [scale_average L]

open Classical in
def atypical (L : ℕ) (δ : ℝ) : Finset ℕ :=
  {n ∈ Ico (2^L) (2^(L+1)) | δ * L ≤ |rowMoment n L - (L : ℝ)/2|}

/-- Count the exceptional rows for any requested error in the coefficient. -/
theorem atypical_bound (L : ℕ) (hL : 0 < L) (δ : ℝ) (hδ : 0 < δ) :
    ((atypical L δ).card : ℝ) / 2^L ≤ 26 / (δ^2 * L) := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hn : (1:ℝ) ≤ L := by exact_mod_cast hL
  have e : (atypical L δ).card * (δ * (L : ℝ))^2 ≤
      (2:ℝ)^L * (5/6 * L + 49/2) := by
    calc
      _ = ∑ _n ∈ atypical L δ, (δ * (L : ℝ))^2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ atypical L δ, (rowMoment n L - (L : ℝ)/2)^2 := by
        refine sum_le_sum fun n hn ↦ ?_
        have h := (mem_filter.mp hn).2
        exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (sq_abs _)
      _ ≤ ∑ n ∈ Ico (2^L) (2^(L+1)), (rowMoment n L - (L : ℝ)/2)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ _ := rowMoment_concentration L
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  have a : 5/6 * (L : ℝ) + 49/2 ≤ 26 * L := by linarith
  linarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (2:ℝ)^L)]

end
end RowLaws
