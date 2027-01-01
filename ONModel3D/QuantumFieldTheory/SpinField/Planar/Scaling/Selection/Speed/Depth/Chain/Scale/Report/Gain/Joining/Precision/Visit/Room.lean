module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Power

/-! Match the outer radius of the affine chart to the boundary of the observed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

open Critical Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Report (Grading)
open Lookup.Symmetry.Interval.Leg (power_width power_top)
open scoped Topology
variable {κ : Type} {F : Frame κ} {m M N : ℕ} (G : Grading F m) (ℓ : ℕ)

/-- The chart uses the entire closed cube through the outermost half cell. -/
def radius (M N : ℕ) := (Recovery.Letter.Bump.mesh N).val * ((M:ℝ)+1/2)

theorem radius_lt (h : M < N) : radius M N < 1/2 := by
  change (width N:ℝ)⁻¹ * ((M:ℝ)+1/2) < 1/2
  rw [inv_mul_lt_iff₀ (Nat.cast_pos.mpr (width_pos N) : (0:ℝ) < _)]
  unfold width
  push_cast
  linarith [(Nat.cast_lt.mpr h : (M:ℝ) < N)]

theorem radius_pos (M N : ℕ) : 0 < radius M N :=
  mul_pos (Recovery.Letter.Bump.mesh N).property (by positivity)

theorem border (h : box M ⊆ box N) (x : ↥(box M)) :
    ‖Letter.Period.Magnetic.Report.center (m := N) ⟨x.val,h x.property⟩‖ +
      (Recovery.Letter.Bump.mesh N).val / 2 ≤ radius M N := by
  rw [Letter.Period.Magnetic.Report.center,Stair.norm_point,div_eq_inv_mul]
  change (width N:ℝ)⁻¹ * ‖x.val‖ + (width N:ℝ)⁻¹ / 2 ≤
    (width N:ℝ)⁻¹ * ((M:ℝ)+1/2)
  rw [mul_add,mul_one_div]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (mem_box_norm.mp x.property)
    (by positivity)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
