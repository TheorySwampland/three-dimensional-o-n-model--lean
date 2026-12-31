module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Commute

/-! The double odd sector is stable under enlarging the support cube
and conditioning on its boundary. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open QuantumFieldTheory.SpinField.Planar
open Stress.Fixed Scaling.Thermal.Detect.Displacement
open PhaseDiagram (rotateConfig)

variable {r s : ℕ} {X : Observable}

theorem Test.enlarge (hX : Test r X) (hrs : r ≤ s) : Test s X :=
  ⟨⟨hX.base.bounded, dependsOn_box_mono hrs hX.base.support, hX.base.invariant, hX.base.odd⟩,
    hX.spin⟩

theorem Test.wall (hX : Test r X) (β : ℝ) (hr : 0 < r) : Test r (Report.wall β r X) := by
  refine ⟨Report.wall_test hX.base hr le_rfl, ?_⟩
  intro σ τ h
  let O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  have ht : τ = rotateConfig O σ := funext fun x => Subtype.ext (h x)
  have he : X ∘ rotateConfig O = (-1 : ℝ) • X := by
    rw [neg_one_smul]
    exact funext fun ω => hX.spin ω _ (fun _ => rfl)
  have hb : IsBoundedObservable (X ∘ rotateConfig O) := he.symm ▸ hX.base.bounded.smul _
  rw [ht, ← Function.comp_apply (f := Report.wall β r X) (g := rotateConfig O),
    ← Report.wall_rotate hX.base.bounded O hb, he, Report.wall_smul, neg_one_smul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
