/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import RowLaws.Witness
import RowLaws.Normal

/-! A contradiction to the scale in Theorem 2.1 of arXiv:1710.10884v1, page 3. -/

open Finset Filter
open scoped Topology Asymptotics
namespace RowLaws
noncomputable section

/-- Count row entries with 2-adic valuation at most a real threshold. -/
def theta (x : ℝ) (n : ℕ) : ℕ :=
  #{k ∈ range (n+1) | ((n.choose k).factorization 2 : ℝ) ≤ x}

def sample (L n k : ℕ) : ℝ := deviation n L k / Real.sqrt L

theorem sample_cdf {L : ℕ} (hL : 0 < L) (n : ℕ) (z : ℝ) :
    empirical (n+1) (sample L n) z =
      (theta (location n L + z * Real.sqrt L) n : ℝ) / (n+1) := by
  have pos : 0 < Real.sqrt (L : ℝ) := by positivity
  have iff1 (k : ℕ) : sample L n k ≤ z ↔
      ((n.choose k).factorization 2 : ℝ) ≤ location n L + z * Real.sqrt L := by
    rw [sample, deviation, div_le_iff₀ pos, sub_le_iff_le_add, add_comm]
  unfold theta empirical
  rw [card_filter, Nat.cast_sum]
  simp only [iff1, Nat.cast_add, Nat.cast_one, apply_ite Nat.cast, Nat.cast_zero]

theorem normalized_bound {L n : ℕ} (hL : 50 ≤ L) (low : 2^L ≤ n) (high : n < 2^(L+1)) :
    ∑ k ∈ range (n+1), (sample L n k)^2 ≤ 4 / 5 * ((n+1 : ℕ) : ℝ) := by
  have pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  simp only [sample, div_pow, Real.sq_sqrt pos.le, Nat.cast_add, Nat.cast_one]
  conv_lhs => simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ pos]
  apply (row_second_moment low high).trans
  have e : (50 : ℝ) ≤ L := by exact_mod_cast hL
  have d : 3 * (L : ℝ) / 4 + 5 / 2 ≤ 4 / 5 * L := by linarith
  linarith [mul_le_mul_of_nonneg_left d (show 0 ≤ (n : ℝ)+1 by positivity)]

/-- A fixed positive discrepancy occurs in every row of every dyadic block from 50 on. -/
theorem all_rows_separated : ∃ ε : ℝ, 0 < ε ∧
    ∀ L : ℕ, 50 ≤ L → ∀ n : ℕ, 2^L ≤ n → n < 2^(L+1) →
    ∃ u : ℝ, ε < |(theta ((L : ℝ) - (Nat.digits 2 n).sum + u) n : ℝ) / (n+1) -
      Phi (u / Real.sqrt L)| := by
  obtain ⟨ε, eps, sep⟩ := normal_separation
  refine ⟨ε, eps, fun L hL n lo hi ↦ ?_⟩
  have p : 0 < L := by omega
  obtain ⟨z, hz⟩ := sep (n+1) (by omega) _ (normalized_bound hL lo hi)
  rw [sample_cdf p, location] at hz
  refine ⟨z * Real.sqrt L, ?_⟩
  rwa [mul_div_cancel_right₀ _ (by positivity : Real.sqrt (L : ℝ) ≠ 0)]

open Classical in
/-- The exceptional rows as defined in the preprint, with the non-strict comparison. -/
def exceptions (ε : ℝ) (L : ℕ) : Finset ℕ :=
  {n ∈ Ico (2^L) (2^(L+1)) | ∃ u : ℝ, ε ≤
    |(theta ((L : ℝ) - (Nat.digits 2 n).sum + u) n : ℝ) / (n+1) - Phi (u / Real.sqrt L)|}

theorem all_exceptions : ∃ ε : ℝ, 0 < ε ∧
    ∀ L : ℕ, 50 ≤ L → (exceptions ε L).card = 2^L := by
  obtain ⟨ε, pos, h⟩ := all_rows_separated
  refine ⟨ε, pos, fun L hL ↦ ?_⟩
  have e : exceptions ε L = Ico (2^L) (2^(L+1)) := by
    classical
    unfold exceptions
    apply filter_true_of_mem
    intro n hn
    obtain ⟨lo, hi⟩ := mem_Ico.mp hn
    obtain ⟨u, hu⟩ := h L hL n lo hi
    exact ⟨u, hu.le⟩
  rw [e, Nat.card_Ico, pow_succ]
  omega

/-- Statement with the variance parameter L as in the v1 preprint. -/
def preprint21 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun L : ℕ ↦ ((exceptions ε L).card : ℝ)) =O[atTop]
      (fun L : ℕ ↦ (2:ℝ)^L / Real.sqrt L)

theorem not_preprint21 : ¬ preprint21 := by
  intro claim
  obtain ⟨ε, pos, e⟩ := all_exceptions
  obtain ⟨C, hC⟩ := (claim ε pos).bound
  have grow : Tendsto (fun L : ℕ ↦ Real.sqrt (L : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨L, lt, hL, h⟩ := ((grow.eventually (eventually_gt_atTop C)).and
    ((eventually_ge_atTop 50).and hC)).exists
  have p : 0 < L := by omega
  have r : 0 < Real.sqrt (L : ℝ) := by positivity
  rw [e L hL, Nat.cast_pow, Nat.cast_ofNat, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ r] at h
  exact (not_le_of_gt (mul_lt_mul_of_pos_left lt (by positivity : (0:ℝ) < 2^L)))
    (by linarith)

end
end RowLaws

#check RowLaws.all_rows_separated
#print RowLaws.preprint21
#print axioms RowLaws.joint_row
#print axioms RowLaws.centered_identity
#print axioms RowLaws.row_second_moment
#print axioms RowLaws.normal_separation
#print axioms RowLaws.normalized_bound
#print axioms RowLaws.all_rows_separated
#print axioms RowLaws.all_exceptions
#print axioms RowLaws.not_preprint21
#print axioms RowLaws.rowMoment_comparison
#print axioms RowLaws.rowMoment_concentration
#print axioms RowLaws.atypical_bound
#print axioms RowLaws.rowMoment_upper
#print axioms RowLaws.rowMoment_witness
