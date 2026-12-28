module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Borel

/-! Sampling a physical channel is measurable jointly in the random
orientation, the height, the physical centre and the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)

namespace Sensor

variable (W : Grid.Window) (k : ℝ) (hk : 1 ≤ k)
    {A : Type} [MeasurableSpace A] {g : A → SpinGroup 3}
    {u : A → ℝ} {a : A → Spacing} {z : A → Point 2}

theorem measurable_sample (hg : Measurable g) (hu : Measurable u)
    (ha : Measurable fun t => (a t).val) (hz : Measurable z)
    (b : Option Axis) (Δ : ℝ) (y : Point 2) :
    Measurable fun t => sample W k hk (g t) (u t) b Δ (a t) (z t) y := by
  simp only [sample_apply,raw]
  have hr : Measurable (fun t => k • ((a t).val⁻¹ • (y - z t))) :=
    (ha.inv.smul (measurable_const.sub hz)).const_smul k
  exact (ha.pow_const _).mul ((hu.sqrt.mul measurable_const).mul
    ((W.continuous_profile k b).measurable.comp (hg.prodMk hr)))

theorem measurable_signal (hg : Measurable g) (hu : Measurable u)
    (ha : Measurable fun t => (a t).val) (hz : Measurable z)
    (b : Option Axis) (Δ : ℝ) (j : Fin 2) :
    Measurable fun p : A × Field 2 => p.2
      (componentTest j (sample W k hk (g p.1) (u p.1) b Δ (a p.1) (z p.1))) :=
  measurable_component (measurable_sample W k hk hg hu ha hz b Δ) j

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
