/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace RowLaws

noncomputable section

/-! A finite obstruction to the standard normal approximation from a moment bound. -/

def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

def upperTail (t : ℝ) : ℝ := (gaussianReal 0 1).real {x | t < x^2}

private theorem tail_int : ∫ t in Ioi 0, upperTail t = 1 := by
  have v := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at v
  simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at v
  have h : Integrable (fun x : ℝ ↦ x^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  rw [h.integral_eq_integral_meas_lt (Eventually.of_forall fun x ↦ sq_nonneg x)] at v
  exact v

private theorem tail_integrable : IntegrableOn upperTail (Ioi 0) := by
  by_contra hf
  have z := integral_undef hf
  rw [tail_int] at z
  exact one_ne_zero z

theorem finite_test : ∃ T : ℝ, 0 < T ∧ 9 / 10 < ∫ t in Ioc 0 T, upperTail t := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 tail_integrable
    (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)
  rw [tail_int] at h
  obtain ⟨T, ht, lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.eventually (lt_mem_nhds (show (9:ℝ)/10 < 1 by norm_num)))).exists
  refine ⟨T, ht, ?_⟩
  simpa only [id_eq, intervalIntegral.integral_of_le ht.le] using lt

lemma tail_le (t : ℝ) (ht : 0 ≤ t) :
    upperTail t ≤ Phi (-Real.sqrt t) + (1 - Phi (Real.sqrt t)) := by
  unfold Phi upperTail
  rw [cdf_eq_real, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  change t < x^2 at hx
  simp only [mem_union, mem_Iic, mem_compl_iff]
  by_contra! h
  have hy : 0 ≤ Real.sqrt t + x := by linarith [h.1]
  nlinarith [Real.sq_sqrt ht, mul_nonneg (sub_nonneg.mpr h.2) hy]

open Finset in
def empirical (N : ℕ) (X : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∑ k ∈ range N, if X k ≤ t then (1:ℝ) else 0) / N

private def layer (x : ℝ) : ℝ → ℝ := (Ioc 0 (x^2)).indicator (fun _ ↦ 1)

private lemma layer_le (x t : ℝ) (ht : 0 < t) :
    (if x ≤ -Real.sqrt t then (1:ℝ) else 0) +
      (1 - if x ≤ Real.sqrt t then 1 else 0) ≤ layer x t := by
  have h := Real.sqrt_pos.mpr ht
  simp only [layer, indicator, mem_Ioc, ht, true_and]
  split_ifs <;> norm_num
  all_goals nlinarith [Real.sq_sqrt ht.le]

private lemma tail_control {N : ℕ} (hN : 0 < N) (X : ℕ → ℝ) (ε : ℝ)
    (close : ∀ z, |empirical N X z - Phi z| ≤ ε) {t : ℝ} (ht : 0 < t) :
    (N : ℝ) * upperTail t ≤ (∑ k ∈ Finset.range N, layer (X k) t) + 2 * ε * N := by
  have h := Finset.sum_le_sum (s := Finset.range N)
    (fun k _ ↦ layer_le (X k) t ht)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at h
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hl := (abs_le.mp (close (-Real.sqrt t))).1
  have hu := (abs_le.mp (close (Real.sqrt t))).2
  unfold empirical at hl hu
  rw [le_sub_iff_add_le, le_div_iff₀ pos] at hl
  rw [sub_le_iff_le_add, div_le_iff₀ pos] at hu
  linarith [mul_le_mul_of_nonneg_left (tail_le t ht.le) pos.le]

private lemma layer_integrable (x T : ℝ) : IntegrableOn (layer x) (Ioc 0 T) :=
  (integrableOn_const (by simp [Real.volume_Ioc])).indicator measurableSet_Ioc

private lemma layer_int (x T : ℝ) :
    (∫ t in Ioc 0 T, layer x t) ≤ x^2 := by
  unfold layer
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
  refine (measureReal_mono inter_subset_right (by simp [Real.volume_Ioc])).trans ?_
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left (sq_nonneg _)]

/-- A fixed positive Kolmogorov distance from the standard normal for all samples
    with a normalized second moment at most four fifths. -/
theorem normal_separation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ), 0 < N → ∀ X : ℕ → ℝ,
      (∑ k ∈ Finset.range N, (X k)^2) ≤ 4 / 5 * N →
      ∃ z, ε < |empirical N X z - Phi z| := by
  obtain ⟨T, hT, big⟩ := finite_test
  let ε := 1 / (20*T)
  refine ⟨ε, by unfold ε; positivity, fun N hN X hX ↦ ?_⟩
  by_contra! close
  have i₁ : ∀ k ∈ Finset.range N,
      Integrable (layer (X k)) (volume.restrict (Ioc 0 T)) :=
    fun k _ ↦ layer_integrable (X k) T
  have i₂ : Integrable (fun _ ↦ 2 * ε * (N : ℝ)) (volume.restrict (Ioc 0 T)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have i₃ : Integrable upperTail (volume.restrict (Ioc 0 T)) :=
    tail_integrable.mono_set Ioc_subset_Ioi_self
  have lim := setIntegral_mono_on (i₃.const_mul (N : ℝ))
    ((integrable_finsetSum _ i₁).add i₂) measurableSet_Ioc
    (fun t ht ↦ tail_control hN X ε close ht.1)
  simp only [Pi.add_apply, integral_const_mul, integral_add (integrable_finsetSum _ i₁) i₂,
    integral_finsetSum _ i₁, setIntegral_const, Real.volume_real_Ioc,
    sub_zero, max_eq_left hT.le, smul_eq_mul] at lim
  have small := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ layer_int (X k) T
  have eq : T * (2 * ε * N) = (N : ℝ) / 10 := by
    unfold ε
    field_simp
    ring
  have np : 0 < (N : ℝ) := by exact_mod_cast hN
  linarith [mul_lt_mul_of_pos_left big np]

end
end RowLaws
