module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Weak

/-! # Convergence of a positive part from a one-sided Laplace estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Filter
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {Ω : Type} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {ν : ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω'}
  {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {C : ℝ}

private theorem bounded_max_zero {f : Ω → ℝ} (hf : Bounded f) :
    Bounded (fun ω => max (f ω) 0) := by
  obtain ⟨A, hA⟩ := hf.bound
  refine ⟨hf.meas.max measurable_const, A, fun ω => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hA ω)) ((abs_nonneg _).trans (hA ω))

private theorem positive_pow (x : ℝ) : (max x 0 ^ 2)^2 ≤ 24 * Real.exp x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
    have hh := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp x h 4)
    norm_num [Nat.factorial] at hh
    linarith only [hh]
  · rw [max_eq_right h]
    simp only [zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem positive_sq_limit (hX : ∀ n, Bounded (X n)) (hY : ∀ n, Bounded (Y n))
    (hZ : Measurable Z)
    (hw : Tendsto (fun n => ν.map (X n)) atTop (𝓝 (μ.map Z)))
    (he : Tendsto (fun n => ∫ ω, (Y n ω - X n ω)^2 ∂ν.toMeasure) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, (∫ ω, Real.exp (Y n ω) ∂ν.toMeasure) ≤ C) :
    Integrable (fun ω => (max (Z ω) 0)^2) μ.toMeasure ∧
      Tendsto (fun n => ∫ ω, (max (X n ω) 0)^2 ∂ν.toMeasure) atTop
        (𝓝 (∫ ω, (max (Z ω) 0)^2 ∂μ.toMeasure)) := by
  have hw' := weak_of_sq hX hY hZ hw he
  have hi : ∀ᶠ n in atTop, Integrable (fun ω => ((max (Y n ω) 0)^2)^2) ν.toMeasure ∧
      (∫ ω, ((max (Y n ω) 0)^2)^2 ∂ν.toMeasure) ≤ 24 * C := by
    filter_upwards [hb] with n hn
    have hm := (((bounded_max_zero (hY n)).pow 2).pow 2).integrable ν.toMeasure
    refine ⟨hm, (integral_mono hm (((bounded_exp (hY n)).const_mul 24).integrable _)
      (fun ω => positive_pow (Y n ω))).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hn (by norm_num)
  obtain ⟨hz, ht⟩ := weak_integral (fun n => (hY n).meas) hZ hw'
    (show Continuous fun x : ℝ => (max x 0)^2 by fun_prop) hi
  refine ⟨hz, sq_limit_of_error (fun n => bounded_max_zero (hX n))
    (fun n => bounded_max_zero (hY n)) ?_ ht⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) he
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((((hY n).sub (hX n)).pow 2).integrable _) (ae_of_all _ fun ω => ?_)
  have hm : |max (Y n ω) 0 - max (X n ω) 0| ≤ |Y n ω - X n ω| := by
    exact abs_max_sub_max_le_abs (Y n ω) (X n ω) 0
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hm 2

private theorem square_parts (x : ℝ) : x^2 = (max x 0)^2 + (max (-x) 0)^2 := by
  rcases le_total 0 x with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

theorem sq_limit_parts (hX : ∀ n, Bounded (X n))
    (hb : ∀ t : ℝ, Integrable (fun ω => (max (t * Z ω) 0)^2) μ.toMeasure ∧
      Tendsto (fun n => ∫ ω, (max (t * X n ω) 0)^2 ∂ν.toMeasure) atTop
        (𝓝 (∫ ω, (max (t * Z ω) 0)^2 ∂μ.toMeasure))) :
    Integrable (fun ω => Z ω^2) μ.toMeasure ∧
      Tendsto (fun n => ∫ ω, X n ω^2 ∂ν.toMeasure) atTop
        (𝓝 (∫ ω, Z ω^2 ∂μ.toMeasure)) := by
  have hp := hb 1
  have hn := hb (-1)
  simp only [one_mul, neg_one_mul] at hp hn
  have he (n) : (∫ ω, X n ω^2 ∂ν.toMeasure) =
      (∫ ω, (max (X n ω) 0)^2 ∂ν.toMeasure) +
        ∫ ω, (max (-X n ω) 0)^2 ∂ν.toMeasure := by
    rw [← integral_add (((bounded_max_zero (hX n)).pow 2).integrable ν.toMeasure)
      (((bounded_max_zero (hX n).neg).pow 2).integrable ν.toMeasure)]
    exact integral_congr_ae (ae_of_all _ fun ω => square_parts _)
  have hz : (fun ω => Z ω ^ 2) =
      fun ω => (max (Z ω) 0)^2 + (max (-Z ω) 0)^2 := funext fun _ => square_parts _
  rw [hz, integral_add hp.1 hn.1]
  exact ⟨hp.1.add hn.1, (hp.2.add hn.2).congr fun n => (he n).symm⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
