/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
namespace RowLaws

noncomputable section

/-! Finite row identities for arbitrary nested moduli. -/

/-- The threshold length is the number of no-carry residues. -/
def cut (n m : ℕ) := n % m + 1

/-- The probability of no carry under a uniform residue. -/
def u (n m : ℕ) : ℝ := cut n m / (m : ℝ)

/-- The carry indicator minus its complete-period mean. -/
def centered (n m k : ℕ) : ℝ := u n m - if k % m < cut n m then 1 else 0

def energy (n m : ℕ) : ℝ := (m : ℝ) * u n m * (1 - u n m)

variable {a b : ℕ}

theorem cut_le (n : ℕ) (ha : 0 < a) : cut n a ≤ a :=
  Nat.mod_lt n ha

theorem u_bounds (n : ℕ) (ha : 0 < a) : 0 ≤ u n a ∧ u n a ≤ 1 := by
  refine ⟨by unfold u; positivity, ?_⟩
  rw [u, div_le_iff₀ (by positivity : 0 < (a : ℝ)), one_mul]
  exact_mod_cast cut_le n ha

theorem energy_bounds (n : ℕ) (ha : 0 < a) :
    0 ≤ energy n a ∧ energy n a ≤ (a : ℝ) / 4 := by
  obtain ⟨h₁, h₂⟩ := u_bounds n ha
  unfold energy
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h₂), ?_⟩
  have lu : u n a * (1 - u n a) ≤ 1 / 4 := by nlinarith [sq_nonneg (u n a - 1 / 2)]
  rw [mul_assoc, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left lu (by positivity)

private lemma blocks (f : ℕ → ℝ) (m q r : ℕ)
    (period : ∀ t k : ℕ, f (m * t + k) = f k) :
    ∑ k ∈ range (m * q + r), f k =
      q * (∑ k ∈ range m, f k) + ∑ k ∈ range r, f k := by
  have whole : ∑ k ∈ range (m * q), f k = q * ∑ k ∈ range m, f k := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      simp_rw [period q]
  rw [sum_range_add, whole]
  simp_rw [period q]

theorem centered_period (n : ℕ) (hab : a ∣ b) (t k : ℕ) :
    centered n a (b * t + k) = centered n a k := by
  have hm := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hab t)
  simp [centered, Nat.add_mod, hm]

theorem partial_sum (n : ℕ) (ha : 0 < a) :
    ∑ k ∈ range (cut n a), centered n a k = -energy n a := by
  have e : (a : ℝ) * u n a = cut n a := by
    unfold u
    field_simp
  calc
    _ = ∑ _k ∈ range (cut n a), (u n a - 1) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have h := mem_range.mp hk
      rw [centered, Nat.mod_eq_of_lt (h.trans_le (cut_le n ha)), ite_eq_left h]
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← e, energy]
      ring

private lemma cut_filter (n : ℕ) (ha : 0 < a) :
    {k ∈ range a | k % a < cut n a} = range (cut n a) := by
  ext k
  simp only [mem_filter, mem_range]
  exact ⟨fun ⟨lt, h⟩ ↦ by rwa [Nat.mod_eq_of_lt lt] at h,
    fun h ↦ ⟨h.trans_le (cut_le n ha), by rwa [Nat.mod_eq_of_lt (h.trans_le (cut_le n ha))]⟩⟩

theorem centered_sum (n : ℕ) (ha : 0 < a) :
    ∑ k ∈ range a, centered n a k = 0 := by
  have e : (a : ℝ) * u n a = cut n a := by
    unfold u
    field_simp
  have h := cut_filter n ha
  unfold centered
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, e, ← sum_filter, h]
  simp

theorem centered_sum_multiple (n : ℕ) (ha : 0 < a) (hab : a ∣ b) :
    ∑ k ∈ range b, centered n a k = 0 := by
  obtain ⟨q, rfl⟩ := hab
  simpa [centered_sum n ha] using
    blocks (centered n a) a q 0 (centered_period n dvd_rfl)

theorem centered_row_sum (n : ℕ) (ha : 0 < a) :
    ∑ k ∈ range (n+1), centered n a k = -energy n a := by
  have e : a * (n/a) + cut n a = n+1 := by rw [cut, ← Nat.add_assoc, Nat.div_add_mod]
  simpa only [e, centered_sum n ha, mul_zero, zero_add, partial_sum n ha] using
    blocks (centered n a) a (n/a) (cut n a) (centered_period n dvd_rfl)

theorem nested_cut_sum (n : ℕ) (ha : 0 < a) (hab : a ∣ b) :
    ∑ k ∈ range (cut n b), centered n a k = -energy n a := by
  have e : cut (n % b) a = cut n a := by simp [cut, Nat.mod_mod_of_dvd n hab]
  have z : centered (n % b) a = centered n a := by
    funext k
    simp only [centered, u, e]
  have eq : energy (n % b) a = energy n a := by simp only [energy, u, e]
  simpa only [z, eq, cut] using centered_row_sum (n % b) ha

private theorem centered_eq (n b k : ℕ) :
    centered n b k = u n b - if k % b < cut n b then 1 else 0 := rfl

theorem joint_prefix (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
    ∑ k ∈ range (cut n b), centered n a k * centered n b k =
      energy n a * (1 - u n b) := by
  calc
    _ = ∑ k ∈ range (cut n b), centered n a k * (u n b - 1) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have h := mem_range.mp hk
      rw [centered_eq n b, Nat.mod_eq_of_lt (h.trans_le (cut_le n hb)), ite_eq_left h]
    _ = _ := by rw [← sum_mul, nested_cut_sum n ha hab]; ring

theorem joint_period (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
    ∑ k ∈ range b, centered n a k * centered n b k = energy n a := by
  have h := cut_filter n hb
  simp only [centered_eq n b, mul_sub, mul_ite, mul_one, mul_zero]
  rw [sum_sub_distrib, ← sum_mul, centered_sum_multiple n ha hab, ← sum_filter,
    h, nested_cut_sum n ha hab]
  ring

/-- Exact centered cross moment, with the final incomplete period included. -/
theorem joint_row (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
    ∑ k ∈ range (n+1), centered n a k * centered n b k =
      energy n a * (((n / b : ℕ) : ℝ) + 1 - u n b) := by
  let f (k : ℕ) := centered n a k * centered n b k
  have per : ∀ t k, f (b*t+k) = f k := by
    intro t k
    unfold f
    rw [centered_period n hab, centered_period n dvd_rfl]
  have e : b * (n/b) + cut n b = n+1 := by rw [cut, ← Nat.add_assoc, Nat.div_add_mod]
  have row := blocks f b (n/b) (cut n b) per
  unfold f at row
  rw [e, joint_period n ha hb hab, joint_prefix n ha hb hab] at row
  rw [row]
  ring

end
end RowLaws
