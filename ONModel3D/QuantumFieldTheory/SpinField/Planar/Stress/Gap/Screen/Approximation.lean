module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Truncation

/-!
# Polynomial approximation of a measured wall prediction

The fourth moment controls the tail removed before applying the noisy
report. The polynomial fit keeps the original annulus, and all bounds
are uniform over both the radius and the inner observable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (SingleBox wall)
open Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem scaled_error (ν : ProbabilityMeasure (SpinConfiguration 2))
    (M : ℝ) (Y Z : Observable) :
    (∫ σ, |(M • Y) σ - (M • Z) σ|^2 ∂ν.toMeasure) =
      M^2 * ∫ σ, |Y σ - Z σ|^2 ∂ν.toMeasure := by
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, sq_abs, mul_pow, integral_const_mul]

/-- A finite sum of products of single-color magnetic windows approximates
the conditional prediction in the full lattice state. -/
theorem polynomial_approximation (hν : IsFreeBoundaryState betaChi ν) (h : SingleBox ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
      IsBoundedObservable X → DependsOn X (box (6*r) : Set Site) →
      (∫ σ, |X σ|^4 ∂ν.toMeasure) ≤ 1 →
      ∃ P : Poly r, P.Bound ν d C ∧ (∫ σ, |wall (12*r) X σ - P.eval σ|^2 ∂ν.toMeasure) ≤ ε^2 := by
  let M := 2 / ε
  have hM : 0 < M := by unfold M; positivity
  have hd : 0 < ε / (2 * M) := by positivity
  obtain ⟨d,hfit⟩ := unit_fit hν h hd
  refine ⟨d,1 + d + |M| * d,by positivity,?_⟩
  filter_upwards [hfit] with r hr X hX hx h₄
  let T := truncate M X
  have hb : IsBoundedObservable T :=
    ⟨measurable_truncate hX.1 M,1,bound_truncate hM X⟩
  obtain ⟨P,hP,hp⟩ := hr T hb.1 (support_truncate M hx) (bound_truncate hM X)
  refine ⟨Approximation.scale M P,bound_scale M hP,?_⟩
  rw [eval_scale]
  have hu : IsBoundedObservable (wall (12*r) X) := hX.gibbsAverage _
  have hv : IsBoundedObservable (wall (12*r) T) := hb.gibbsAverage _
  refine (chain ν hu (hv.smul M) ((bounded P).smul M)).trans ?_
  rw [scaled_error ν M (wall (12*r) T) P.eval]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (truncation_wall hν hX hM h₄ (12*r)) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg M))
      (by norm_num))).trans_eq ?_
  rw [show M⁻¹ = ε / 2 from inv_div 2 ε,
    show M^2 * (ε / (2*M))^2 = (ε / 2)^2 by field_simp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
