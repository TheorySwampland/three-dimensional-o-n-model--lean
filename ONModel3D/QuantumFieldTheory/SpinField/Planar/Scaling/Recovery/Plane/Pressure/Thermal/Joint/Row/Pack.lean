module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Belt

/-! Tensor coordinates for both pairs of columns including the two exposed time ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Balance.Heat.Board.Layer (legs gram)

variable (n : ℕ) (d a y : ℕ+)

def pack : (World d a y → Angular.Bits n) ≃ Spins n d y × Spins n a y :=
  ((layout d a y).symm.arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((flatten n d y).symm.prodCongr (flatten n a y).symm))

@[simp] theorem pack_west (x : World d a y → Angular.Bits n) :
    (pack n d a y x).1 = west n d a y x := by
  change (flatten n d y).symm (fun p => x (layout d a y (.inl p))) = _
  simp only [layout_left,west,Function.comp_def]

@[simp] theorem pack_east (x : World d a y → Angular.Bits n) :
    (pack n d a y x).2 = east n d a y x := by
  change (flatten n a y).symm (fun p => x (layout d a y (.inr p))) = _
  simp only [layout_right,east,Function.comp_def]

theorem pack_legs (x i : World d a y → Angular.Bits n) :
    legs n x i =
      legs n (x ∘ left d a y) (i ∘ left d a y) *
      legs n (x ∘ right d a y) (i ∘ right d a y) := by
  unfold legs
  rw [← (layout d a y).prod_comp (fun p => gram n (x p) (i p)),Fintype.prod_sum_type]
  simp only [layout_left,layout_right,Function.comp_apply]

def eastRim : (Rim y → Angular.Bits n) ≃ Faces n y :=
  ((mate y).arrowCongr (Equiv.refl _)).trans (rim n y).symm

theorem east_legs (x : World d a y → Angular.Bits n) (v : Rim y → Angular.Bits n) :
    legs n (x ∘ right d a y ∘ pin a y ∘ mate y) v =
    legs n (x ∘ right d a y ∘ pin a y) (rim n y (eastRim n y v)) := by
  unfold legs
  refine Fintype.prod_equiv (mate y) _ _ fun r => ?_
  simp only [eastRim,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.arrowCongr_apply,
    Function.comp_apply,Equiv.symm_apply_apply,Equiv.refl_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
