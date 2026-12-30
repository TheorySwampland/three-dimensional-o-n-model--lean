module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Even

/-! The odd term gains more than two powers and the centered term more than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff

theorem odd_gain : ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
    Gain (2+ε) (fun X => ∀ σ, X (σ ∘ Neg.neg) = -X σ) := by
  obtain ⟨R,θ,ε,C,hθ,hε,hε',hC,ho⟩ := Mirror.oddGain
  refine ⟨ε,hε,hε',gain_of_mirror (R := R) (by positivity) hθ hC ?_⟩
  intro b r s X B hr hR hs hm hx hp
  exact ho b r s X B hr hR (by omega) hm hx.scalar hp hx.moment

theorem even_gain : ∃ δ : ℝ, 1 < δ ∧ δ < 3/2 ∧ Gain δ (fun _ => True) := by
  obtain ⟨δ,K,hδ,hδ',hK,he⟩ := Contact.Neutral.decay
  have hk := zero_lt_one.trans_le hK
  refine ⟨δ,hδ,hδ',gain_of_mirror (R := 1) (zero_lt_one.trans hδ) one_pos
    (by positivity : 0 < K * 2 ^ δ) ?_⟩
  intro b r s X B hr _ hs _ hx _
  have h₄ : lpNorm X 4 (XY.freeState b).toMeasure ≤ B := by
    have hi : MemLp X 6 (XY.freeState b).toMeasure :=
      hx.scalar.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
    refine le_trans ?_ (hx.moment _ (.inl rfl))
    exact ENNReal.toReal_mono hi.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  exact (Mirror.even_le he (zero_lt_one.trans hδ).le hk.le hr hs hx.scalar hx.centered).trans
    (mul_le_mul_of_nonneg_left h₄ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor
end
