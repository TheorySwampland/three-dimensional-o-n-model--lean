module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cumulant
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The covariance of exponentials by the tilted covariances

The mixed derivative of the logarithm is integrated over the unit
square. The loss is one high exponential moment with an arbitrarily
small factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cumulant

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
  {H K : Ω → ℝ} (hH : Tame H) (hK : Tame K)
include hH hK

theorem value_cont {F : Ω → ℝ} (hF : Tame F) :
    Continuous fun p : ℝ × ℝ => value ρ H K F p.1 p.2 := by
  obtain ⟨c, hc⟩ := hF.2
  obtain ⟨d, hd⟩ := hH.2
  obtain ⟨e, he⟩ := hK.2
  refine continuous_iff_continuousAt.mpr fun p => continuousAt_of_dominated
    (bound := fun _ => c * Real.exp ((|p.1| + 1) * d + (|p.2| + 1) * e))
    (.of_forall fun x => (hF.1.mul ((hH.1.const_mul _).add
      (hK.1.const_mul _)).exp).aestronglyMeasurable) ?_ (integrable_const _)
    (.of_forall fun ω => ?_)
  · filter_upwards [Metric.ball_mem_nhds p one_pos] with x hx
    refine .of_forall fun ω => ?_
    have hx' := Metric.mem_ball.mp hx
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hx'
    have h₁ : |x.1| ≤ |p.1| + 1 := by linarith [abs_sub_abs_le_abs_sub x.1 p.1]
    have h₂ : |x.2| ≤ |p.2| + 1 := by linarith [abs_sub_abs_le_abs_sub x.2 p.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hc ω) (Real.exp_le_exp.mpr (add_le_add ?_ ?_)) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hc ω))
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul h₁ (hd ω) (abs_nonneg _) (by positivity)
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul h₂ (he ω) (abs_nonneg _) (by positivity)
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ =>
      F ω * Real.exp (x.1 * H ω + x.2 * K ω)).continuousAt

theorem tiltedCov_cont : Continuous fun p : ℝ × ℝ => tiltedCov ρ H K p.1 p.2 := by
  have h1 : Tame fun _ : Ω => (1 : ℝ) := ⟨measurable_const, 1, fun _ => by simp⟩
  have hn := fun p : ℝ × ℝ => (value_pos ρ hH hK p.1 p.2).ne'
  exact ((value_cont ρ hH hK (hH.mul hK)).div (value_cont ρ hH hK h1) hn).sub
    (((value_cont ρ hH hK hH).div (value_cont ρ hH hK h1) hn).mul
      ((value_cont ρ hH hK hK).div (value_cont ρ hH hK h1) hn))

omit hH hK [IsProbabilityMeasure ρ] in
variable (H K) in
/-- The exponential moment that pays for the exchange. -/
def moment : ℝ := ∫ ω, Real.exp (2 * (|H ω| + |K ω|)) ∂ρ

private theorem tame_abs : Tame fun ω => |H ω| + |K ω| := by
  obtain ⟨d, hd⟩ := hH.2
  obtain ⟨e, he⟩ := hK.2
  refine ⟨(continuous_abs.measurable.comp hH.1).add (continuous_abs.measurable.comp hK.1),
    d + e, fun ω => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add (hd ω) (he ω)

theorem one_le_moment : 1 ≤ moment ρ H K := by
  have h := integral_mono (μ := ρ) (integrable_const (1 : ℝ))
    ((tame_abs hH hK).exp 2).integrable fun ω => Real.one_le_exp (by positivity)
  exact le_trans (le_of_eq (by simp)) h

/-- Every value in the unit square is bounded by the moment. -/
theorem value_le {F : Ω → ℝ}
    (hb : ∀ ω, |F ω| ≤ Real.exp (|H ω| + |K ω|)) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |value ρ H K F u v| ≤ moment ρ H K := by
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun ω => abs_nonneg _) ((tame_abs hH hK).exp 2).integrable
    (.of_forall fun ω => ?_))
  change |F ω * Real.exp _| ≤ Real.exp _
  rw [abs_mul, abs_of_pos (Real.exp_pos _), two_mul, Real.exp_add (|H ω| + |K ω|)]
  refine mul_le_mul (hb ω) (Real.exp_le_exp.mpr (add_le_add ?_ ?_)) (Real.exp_pos _).le
    (Real.exp_pos _).le
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2

/-- The partition function is bounded below by the inverse moment. -/
theorem value_ge {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    1 ≤ moment ρ H K * value ρ H K (fun _ => 1) u v := by
  let B := moment ρ H K
  have hB : 0 < B := one_pos.trans_le (one_le_moment ρ hH hK)
  have hi : Integrable (fun ω => 1 * Real.exp (u * H ω + v * K ω)) ρ := by
    have h := ((hH.exp u).mul (hK.exp v)).integrable (ρ := ρ)
    simpa only [one_mul, Real.exp_add] using h
  have hm := ((tame_abs hH hK).exp 2).integrable (ρ := ρ)
  have h := integral_mono (μ := ρ) ((integrable_const (2 / B)).sub (hm.const_mul (1 / B ^ 2)))
    hi fun ω => ?_
  · simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_const _) (hm.const_mul _), integral_const_mul,
      integral_const] at h
    change _ ≤ value ρ H K (fun _ => 1) u v at h
    have he : (1 / B ^ 2) * B = 1 / B := by field_simp
    change _ - 1 / B ^ 2 * B ≤ _ at h
    rw [he, probReal_univ, one_smul] at h
    have h' := mul_le_mul_of_nonneg_left h hB.le
    refine le_trans (le_of_eq ?_) h'
    field_simp
    norm_num
  · let X := u * H ω + v * K ω
    have h₁ : -X ≤ 2 * (|H ω| + |K ω|) := by
      have a := neg_abs_le (H ω)
      have b := neg_abs_le (K ω)
      have a' := abs_nonneg (H ω)
      have b' := abs_nonneg (K ω)
      have := hu.1
      have := hu.2
      have := hv.1
      have := hv.2
      simp only [X]
      nlinarith
    have h₂ := Real.exp_le_exp.mpr h₁
    have h₃ : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
    have h₄ := Real.exp_pos X
    have h₅ := sq_nonneg (Real.exp X - 1 / B)
    have h₆ : 2 / B - 1 / B ^ 2 * Real.exp (-X) ≤ Real.exp X := by
      have h₇ : Real.exp X * (2 / B - 1 / B ^ 2 * Real.exp (-X)) ≤ Real.exp X * Real.exp X := by
        have : Real.exp X * (2 / B - 1 / B ^ 2 * Real.exp (-X)) =
            2 * Real.exp X * (1 / B) - (1 / B) ^ 2 * (Real.exp X * Real.exp (-X)) := by ring
        rw [this, h₃]
        nlinarith
      exact le_of_mul_le_mul_left h₇ h₄
    simp only [Pi.sub_apply]
    change _ ≤ 1 * Real.exp X
    rw [one_mul]
    refine le_trans (sub_le_sub_left ?_ _) h₆
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cumulant
end
