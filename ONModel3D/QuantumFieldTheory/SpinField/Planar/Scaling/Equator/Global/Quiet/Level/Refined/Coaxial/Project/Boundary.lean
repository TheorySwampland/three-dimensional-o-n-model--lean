module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Transit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Gap

/-! Outside the common base, the top cap is strictly on the positive
side of the marker plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Stack.Portal (Rigid place)
open Refined.Stack (Local stage probe)
open scoped Pointwise RealInnerProductSpace

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z y : ℂ}
    {A B : Set ℂ}

theorem gap_positive (ha : Pencil.Small a) (hw : w ∈ widths)
    (hy : y ∈ Pencil.top a w) (hn : y ∉ Pencil.base a w) :
    0 < gap a (Stack.Guide.turn w (stereo y)) := by
  have hl : y ∉ Pencil.left a w := fun he => hn
    (by rw [← Pencil.common]; exact ⟨he,hy⟩)
  have hr : y ∈ Pencil.right a w := Or.resolve_right hy (fun he => hl he.1)
  change 0 < Pencil.level a - Pencil.radial w (stereo y)
  by_contra! h
  exact hl (lt_of_le_of_lt (mul_le_mul_of_nonpos_right (Pencil.order ha hw) h)
    (show Pencil.slope a (w+Pencil.delta)*(Pencil.level a - Pencil.radial w (stereo y)) <
      Pencil.inward w (stereo y) from hr))

theorem top_wide (a w : ℝ) : Pencil.top a w ⊆ Pencil.wide a w := by
  rw [← Pencil.unites]
  exact subset_union_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
