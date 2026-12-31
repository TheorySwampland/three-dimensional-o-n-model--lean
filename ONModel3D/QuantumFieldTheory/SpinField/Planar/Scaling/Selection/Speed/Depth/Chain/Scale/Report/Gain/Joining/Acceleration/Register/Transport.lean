module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Order


/-! The child tiles and the finite lists of rooted clusters transform
bijectively under parent translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

theorem tile_shift (m : ℕ) (z y : Site) :
    Block.tile 0 m (z+y) = shift (width m • z) (Block.tile 0 m y) := by
  ext x
  obtain ⟨x,rfl⟩ := (Equiv.addLeft (width m • z)).surjective x
  change width m • z + x ∈ Block.tile 0 m (z+y) ↔
    width m • z + x ∈ shift (width m • z) (Block.tile 0 m y)
  rw [add_mem,Block.mem_tile,Block.mem_tile,parent_shift,add_right_inj]

theorem move_mem_fiber (m : ℕ) (H : ℝ) (z y : Site) (n : ℕ) (D : Finset (Finset Site)) :
    move m z D ∈ fiber m H (z+y) n ↔ D ∈ fiber m H y n := by
  rw [mem_fiber,mem_fiber,cluster_move,size_move]
  exact and_congr_right fun h => by rw [h.1.output_move,add_mem]

def fiberEquiv (m : ℕ) (H : ℝ) (z y : Site) (n : ℕ) :
    ↥(fiber m H y n) ≃ ↥(fiber m H (z+y) n) where
  toFun D := ⟨move m z D.val,(move_mem_fiber _ _ _ _ _ _).mpr D.property⟩
  invFun E := ⟨move m (-z) E.val,by
    rw [← move_mem_fiber m H z y n,show move m z (move m (-z) E.val) = E.val by
      simpa only [neg_neg] using move_cancel m (-z) E.val]
    exact E.property⟩
  left_inv D := Subtype.ext (move_cancel m z D.val)
  right_inv E := Subtype.ext (by simpa only [neg_neg] using move_cancel m (-z) E.val)

theorem fiberEquiv_apply (m : ℕ) (H : ℝ) (z y : Site) (n : ℕ) (D : ↥(fiber m H y n)) :
    (fiberEquiv m H z y n D).val = move m z D.val := rfl

theorem fiber_shift (m : ℕ) (H : ℝ) (z y : Site) (n : ℕ) :
    fiber m H (z+y) n = (fiber m H y n).image (move m z) := by
  ext D
  rw [mem_image]
  constructor
  · intro h
    obtain ⟨E,he⟩ := (fiberEquiv m H z y n).surjective ⟨D,h⟩
    exact ⟨_,E.property,congrArg Subtype.val he⟩
  rintro ⟨E,hE,rfl⟩
  exact (move_mem_fiber _ _ _ _ _ _).mpr hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
