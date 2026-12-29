module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Cost

/-! The magnetic tensor measured at one positive physical width.
Its nine entries use one common affine strain response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Reconstructs Scales)
open QFTInfra.Field.CorrelationFunction
open Stress.Shear.Net (Space localSpace)
open Stress.Shear.Net.Law

open Stress.Fixed.Construction.Mesh
variable (μ : FieldLaw 2) (W : Grid.Window) (H : Grid.Marks)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (M Δ : ℝ) (a : Spacing) (x : Point 2)

def tensor (i j : Fin 3) : Space μ :=
  affinePlan μ (Grid.Net.law H).toMeasure (Sensor.table W H k hk M Δ a x) M
    (Sensor.intensity k a) (Grid.entry i j)

theorem symmetric (i j : Fin 3) :
    tensor μ W H k hk M Δ a x i j = tensor μ W H k hk M Δ a x j i := by
  unfold tensor
  rw [entry_symm]

variable {μ M Δ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}

theorem field (hM : 1 ≤ M) (hm : FirstZero.RegularLaw μ) (hw : Reconstructs μ N J)
    (hd : Scales μ Δ) :
    let X := tensor μ W H k hk M Δ a x
    (∀ i j, X i j ∈ localSpace μ x (203*a.val*M)) ∧ (∑ i, X i i) = 0 := by
  intro X
  have h := Sensor.design W H k hk a x hM hm hw hd
  constructor
  · intro i j
    obtain ⟨_,hv⟩ := h.affine_plan (Grid.entry i j)
    exact (hv.local_plan hm (Grid.Net.law H).toMeasure (Sensor.intensity k a)).1
  let L := strain h hm (Grid.Net.law H).toMeasure (Sensor.intensity k a)
  change (∑ i, L (Grid.entry i i)) = 0
  rw [← map_sum,entry_sum,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
