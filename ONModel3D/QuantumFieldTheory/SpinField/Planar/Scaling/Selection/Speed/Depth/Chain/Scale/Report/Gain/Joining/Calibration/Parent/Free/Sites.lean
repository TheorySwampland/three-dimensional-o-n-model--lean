module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Sites
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Children

/-! A free parent uses precisely the ordinary positions of its
active zone, in the actual packet enumeration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Precision.Raise (children child_free child_cover child_used)
open Register (Packet)
open scoped Classical

variable {m : ℕ} {H : ℝ} (z : Site) (S : Finset (Grid m))

theorem packet (H : ℝ) : Packet H ∅ := ⟨by simp,by simp⟩

theorem output (m : ℕ) (z : Site) : Register.output m ∅ ⊆ {z} := by
  simp [Register.output]

def grid := Precision.Raise.children S {z} ∅

theorem eq : grid z S = S.image (address z) := by
  simp [grid,Precision.Raise.children,Register.support]

theorem mem (j : Grid m) : address z j ∈ grid z S ↔ j ∈ S := by
  rw [eq,mem_image]
  constructor
  · rintro ⟨k,hk,he⟩
    exact (Parent.injective z he) ▸ hk
  exact fun h => ⟨j,h,rfl⟩

def send (j : ↥S) : ↥(grid z S) := ⟨address z j.val,(mem z S _).mpr j.property⟩

def e : ↥S ≃ ↥(grid z S) := Equiv.ofBijective (send z S) (by
  refine ⟨fun _ _ he => Subtype.ext (Parent.injective z (congrArg Subtype.val he)),?_⟩
  intro x
  obtain ⟨j,hj,he⟩ := mem_image.mp (show x.val ∈ S.image (address z) by rw [← eq]; exact x.property)
  exact ⟨⟨j,hj⟩,Subtype.ext he⟩)

def index : Fin (grid z S).card ≃ ↥S := (grid z S).equivFin.symm.trans (e z S).symm

theorem index_eq (k : Fin (grid z S).card) :
    address z (index z S k).val = ((grid z S).equivFin.symm k).val :=
  congrArg Subtype.val ((e z S).apply_symm_apply _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
