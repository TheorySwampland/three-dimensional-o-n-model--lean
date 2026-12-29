module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Grid.Drop
import Mathlib.GroupTheory.Index

/-! Every fiber of the doubled torus has eight points. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid

open StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube project project_surjective)

private theorem drop_surjective (L : Side) : Function.Surjective (drop L) := by
  intro a
  obtain ⟨x,rfl⟩ := project_surjective L a
  exact ⟨project (twice L) x,drop_project L x⟩

private theorem card_cube (L : Side) : Nat.card (Cube L) = L.val^3 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin 3 → ZMod L.val) = L.val^3
  rw [Fintype.card_pi_const,ZMod.card]

theorem fiber_card (L : Side) (a : Cube L) :
    (Finset.univ.filter fun x => drop L x = a).card = 8 := by
  let F := Finset.univ.filter fun x => drop L x = a
  obtain ⟨b,hb⟩ := drop_surjective L a
  let e : (↑F : Type) ≃ (drop L).ker :=
    { toFun x := ⟨x.val-b,by
        rw [AddMonoidHom.mem_ker,map_sub,hb]
        exact sub_eq_zero.mpr (Finset.mem_filter.mp x.property).2⟩
      invFun y := ⟨y.val+b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [map_add,AddMonoidHom.mem_ker.mp y.property,hb,zero_add]⟩⟩
      left_inv x := Subtype.ext (sub_add_cancel x.val b)
      right_inv y := Subtype.ext (add_sub_cancel_right y.val b) }
  have he : F.card = Nat.card (drop L).ker := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e
  have h := AddSubgroup.card_ker_mul_card_of_surjective (drop_surjective L)
  rw [← he,card_cube,card_cube] at h
  change F.card * L.val^3 = (2*L.val)^3 at h
  rw [mul_pow] at h
  exact Nat.mul_right_cancel (pow_pos (show 0 < L.val from by have := L.property.2; omega) 3) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid
end
