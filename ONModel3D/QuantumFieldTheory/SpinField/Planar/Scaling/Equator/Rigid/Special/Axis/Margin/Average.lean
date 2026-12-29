module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Orbit
public import UniqueCFT.Conformal.Domain.OperatorIntegral

/-! Average a bounded observable along the real-time action of a clock in the strong operator sense. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory
open UniqueCFT.Diamond.Domain (OperatorFamily)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}

/-- Strongly continuous real-time conjugation of one bounded operator. -/
def averageFamily (h : Clock C Ω) (B : E →L[ℂ] E) : OperatorFamily E where
  op t := C (t : ℂ) * B * C (-(t : ℂ))
  continuous x := by
    have hR : Continuous (fun t : ℝ => C (-(t : ℂ)) x) := by
      simpa only [Complex.ofReal_neg,Function.comp_def] using (h.real_strong x).comp continuous_neg
    simpa only [mul_apply_eq_comp,Function.comp_def,id_eq] using
      h.real_joint.comp (continuous_id.prodMk (B.continuous.comp hR))
  bound := ‖B‖
  estimate t x := by
    simp only [mul_apply_eq_comp]
    refine (((C _).le_of_opNorm_le (h.bound (by simp)) _).trans_eq (one_mul _)).trans ?_
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((C _).le_of_opNorm_le (h.bound (by simp)) _).trans_eq (one_mul _)) (norm_nonneg _))

variable {χ : ℝ → ℝ} (h : Clock C Ω) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (B : E →L[ℂ] E)

include h hχ in
theorem average_continuous (x : E) :
    Continuous (fun t : ℝ => χ t • (C (t : ℂ) * B * C (-(t : ℂ))) x) :=
  hχ.smul ((averageFamily h B).continuous x)

omit [CompleteSpace E] in
include hc in
theorem average_compact (x : E) :
    HasCompactSupport (fun t : ℝ => χ t • (C (t : ℂ) * B * C (-(t : ℂ))) x) :=
  hc.smul_right (f' := fun t : ℝ => (C (t : ℂ) * B * C (-(t : ℂ))) x)

include h hχ hc in
theorem average_integrable (x : E) :
    Integrable (fun t : ℝ => χ t • (C (t : ℂ) * B * C (-(t : ℂ))) x) :=
  (averageFamily h B).integrable hχ hc x

/-- The time-conjugated observable smeared by a compactly supported real test. -/
def average : E →L[ℂ] E := (averageFamily h B).average hχ hc

theorem average_apply (x : E) :
    average h hχ hc B x = ∫ t : ℝ, χ t • (C (t : ℂ) * B * C (-(t : ℂ))) x :=
  (averageFamily h B).average_apply hχ hc x

theorem average_mem {N : VonNeumannAlgebra E}
    (hN : ∀ t ∈ tsupport χ, C (t : ℂ) * B * C (-(t : ℂ)) ∈ N) :
    average h hχ hc B ∈ N := by
  rw [← N.commutant_commutant]
  apply OperatorFamily.average_mem_commutant
  intro t ht
  rw [N.commutant_commutant]
  exact hN t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
