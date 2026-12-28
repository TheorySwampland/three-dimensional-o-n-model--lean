module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Definition
import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A coordinate-by-coordinate integration of the shell estimates.
All costs are nonnegative. Lower integrals let the one-step estimates
select auxiliary reports separately at each height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

open Filter
open scoped ENNReal
open Stress.Fixed.Construction.Mesh.Height.Minimum (measurable_cube volume_cube)

variable {n : ℕ}

theorem refresh (i : Fin n) (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ u in cube (Fin n), f u) ≤
      ∫⁻ u in cube (Fin n), ∫⁻ t in Set.Icc (0:ℝ) 1, f (Function.update u i t) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have he : (volume : Measure (Fin n → ℝ)).restrict (cube (Fin n)) =
      Measure.pi (fun _ : Fin n => μ) := by
    rw [volume_pi, cube, Measure.restrict_pi_pi]
  have hm := Stiffness.Mark.measurePreserving_update μ i
  have hx := lintegral_map_le f hm.measurable.aemeasurable (μ :=
    (Measure.pi (fun _ : Fin n => μ)).prod μ)
  rw [hm.map_eq] at hx
  rw [he]
  exact hx.trans (lintegral_prod_le _)

theorem integrate_one (i : Fin n) (f g : (Fin n → ℝ) → ℝ≥0∞)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ∀ u ∈ cube (Fin n), (∫⁻ t in Set.Icc (0:ℝ) 1, g (Function.update u i t)) ≤
      a * f u + b) :
    (∫⁻ u in cube (Fin n), g u) ≤ a * (∫⁻ u in cube (Fin n), f u) + b := by
  apply (refresh i g).trans
  calc
    _ ≤ ∫⁻ u in cube (Fin n), a * f u + b := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurable_cube (Fin n))] with u hu
      exact h u hu
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ha, lintegral_const,
        Measure.restrict_apply_univ, volume_cube, mul_one]

theorem iterate {a b c : ℝ} (ha : 0 ≤ a) (hh : a ≤ 1/2) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : ℕ → (Fin n → ℝ) → ℝ≥0∞)
    (h₀ : ∀ u ∈ cube (Fin n), f 0 u ≤ ENNReal.ofReal c)
    (hs : ∀ i : Fin n, ∀ u ∈ cube (Fin n),
      (∫⁻ t in Set.Icc (0:ℝ) 1, f (i.val + 1) (Function.update u i t)) ≤
        ENNReal.ofReal a * f i.val u + ENNReal.ofReal b) :
    (∫⁻ u in cube (Fin n), f n u) ≤ ENNReal.ofReal (a ^ n * c + 2 * b) := by
  suffices ∀ k ≤ n, (∫⁻ u in cube (Fin n), f k u) ≤ ENNReal.ofReal (a ^ k * c + 2 * b) from
    this n le_rfl
  intro k hk
  induction k with
  | zero =>
    have h : (∫⁻ u in cube (Fin n), f 0 u) ≤ ∫⁻ _u in cube (Fin n), ENNReal.ofReal c := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurable_cube (Fin n))] with u hu
      exact h₀ u hu
    rw [lintegral_const, Measure.restrict_apply_univ, volume_cube, mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by rw [pow_zero]; linarith))
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have hm := integrate_one i (f k) (f (k+1)) ENNReal.ofReal_ne_top (hs i)
    apply hm.trans
    apply (add_le_add (mul_le_mul_right (ih (Nat.le_of_succ_le hk)) _) le_rfl).trans
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (by positivity) hb]
    exact ENNReal.ofReal_le_ofReal (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hh hb])

/-- The number of stages only depends on the initial power and
the uniform one-step gain exponent. -/
theorem choose_count (p : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ n : ℕ, 0 < n ∧ ((p + 1 : ℕ) : ℝ) ≤ α * n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((p + 1 : ℕ) : ℝ) / α)
  have he := (div_lt_iff₀' hα).mp hn
  refine ⟨n, ?_, he.le⟩
  by_contra! h
  have h0 : n = 0 := Nat.eq_zero_of_le_zero h
  simp [h0] at he
  linarith [Nat.cast_nonneg (α := ℝ) p]

theorem power_bound {p : ℕ} {α m C : ℝ} (hc : 0 < C)
    (hn : ((p + 1 : ℕ) : ℝ) ≤ α * n) (hm : 1 ≤ m) :
    (m ^ α)⁻¹ ^ n * (C * m ^ p) + 2 * (4 * C / m ^ 2) ≤ 9 * C / m := by
  have hp : 0 < m := by linarith
  have he : m ^ (p + 1) ≤ (m ^ α) ^ n := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm hn
  have hr : 0 < m ^ (p + 1) := by positivity
  calc
    _ ≤ (m ^ (p + 1))⁻¹ * (C * m ^ p) + 2 * (4 * C / m ^ 2) := by
      rw [inv_pow]
      have hu := one_div_le_one_div_of_le hr he
      rw [one_div, one_div] at hu
      exact add_le_add (mul_le_mul_of_nonneg_right hu (by positivity)) le_rfl
    _ = C / m + 2 * (4 * C / m ^ 2) := by rw [pow_succ]; field_simp
    _ ≤ _ := by
      have hh : 4 * C / m ^ 2 ≤ 4 * C / m :=
        div_le_div_of_nonneg_left (by positivity) hp (by nlinarith)
      have hx : C / m + 2 * (4 * C / m) = 9 * C / m := by ring
      linarith only [hh, hx]

theorem decay {p : ℕ} {α m C : ℝ} (hc : 0 < C)
    (hn : ((p + 1 : ℕ) : ℝ) ≤ α * n) (hm : 1 ≤ m) (hα : 2 ≤ m ^ α)
    (f : ℕ → (Fin n → ℝ) → ℝ≥0∞)
    (h₀ : ∀ u ∈ cube (Fin n), f 0 u ≤ ENNReal.ofReal (C * m ^ p))
    (hs : ∀ i : Fin n, ∀ u ∈ cube (Fin n),
      (∫⁻ t in Set.Icc (0:ℝ) 1, f (i.val + 1) (Function.update u i t)) ≤
        ENNReal.ofReal ((m ^ α)⁻¹) * f i.val u + ENNReal.ofReal (4 * C / m ^ 2)) :
    (∫⁻ u in cube (Fin n), f n u) ≤ ENNReal.ofReal (9 * C / m) := by
  have hp : 0 < m := by linarith
  have hh : (m ^ α)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hα
  exact (iterate (by positivity) hh (by positivity) (by positivity) f h₀ hs).trans
    (ENNReal.ofReal_le_ofReal (power_bound hc hn hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
