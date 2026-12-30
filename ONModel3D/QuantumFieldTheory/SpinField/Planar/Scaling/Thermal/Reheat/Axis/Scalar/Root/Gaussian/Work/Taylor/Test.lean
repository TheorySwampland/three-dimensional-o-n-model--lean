module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedLocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Observed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Color

/-! The centered weighted report is a continuous invariant scalar in its support box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology
open Response.Root (Weight chain root strain Bounded raw centered_bound_of_signal
  measurable_centered_with raw_dependsOn integral_raw)
open Contact (ScalarTest)

local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {T : Grid.Table I}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {L M ℓ K : ℝ} {b : Length.Band}

private theorem root_rotate (b : Length.Band) (hT : Grid.ColorCovariant T)
    (M : ℝ) (w : Weight I) (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : Ω) :
    root (XY.freeState b) M w T (rotateConfig O σ) = root (XY.freeState b) M w T σ := by
  unfold root
  conv_lhs => rw [← (Posterior.noise_turn I O).integral_comp']
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [strain,chain,Posterior.report_turn O (hT.signal O),
    Update.mixed_turn b hT O (Grid.report T σ ξ)]

theorem test (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M) (hL : 0 ≤ L)
    {V : Grid.Net.Public H → Weight (Grid.Net.Index k M)}
    (hw : ∀ ω, Response.Root.Bounded (Grid.Net.table W (XY.freeState b) H k ℓ M ω) M L (V ω))
    (hm : ∀ n i u, Measurable fun ω => V ω n i u) (K : ℝ) :
    let P := Grid.Net.plan W (XY.freeState b) H k ℓ M
    let X := raw (XY.freeState b) ℓ M K P.law P.data V
    ScalarTest (box (Grid.Net.reach ℓ M)) X ∧ (∫ σ, X σ ∂(XY.freeState b).toMeasure) = 0 := by
  intro P X
  obtain ⟨B,hB,hp⟩ := Gaussian.valid W (XY.freeState b) H ℓ hk hM
  obtain ⟨D,hD⟩ := hp.bounded
  refine ⟨⟨?_,?_,raw_dependsOn hp.regular ℓ M K P.law V⟩,
    integral_raw ℓ K P.law hp.measurable hp.regular one_pos hB hM hL hw hm⟩
  · let F (σ : Ω) (ω : P.Ω) := Grid.centered (XY.freeState b)
      (root (XY.freeState b) M (V ω) (P.data ω)) σ
    have hc : Continuous fun σ => ∫ ω, F σ ω ∂P.law.toMeasure := by
      have hmeas := measurable_centered_with (XY.freeState b) hp.measurable hm
      refine continuous_of_dominated (F := F)
        (bound := fun _ => 2 * (L / 4096 * Grid.factor 1 B M P.I *
          (1 + Fintype.card (P.I × Fin 2) * Grid.noiseMoment +
            Fintype.card (P.I × Fin 2) * D ^ 12))) (fun σ => ?_)
        (fun σ => .of_forall fun ω =>
          centered_bound_of_signal (hp.regular ω) (hD ω) one_pos hB hM hL (hw ω) σ)
        (integrable_const _) (.of_forall fun ω => ?_)
      · exact (hmeas.comp (measurable_id.prodMk (measurable_const (a := σ)))).aestronglyMeasurable
      exact (Read.Turn.root_continuous (hp.regular ω) one_pos hB hM hL (hw ω) (hD ω)
        (fun _ => Signal.continuous_field _ _ _)).sub continuous_const
    exact hc.const_mul (K * ℓ⁻¹ ^ 3)
  intro O σ
  unfold X raw
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun ω => ?_))
  exact congrArg (· - _) (root_rotate b (Grid.Net.table_color W (XY.freeState b) H k ℓ M ω)
    M (V ω) O σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor
end
