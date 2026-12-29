module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Belt.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Seam
import Mathlib.Tactic.Ring

/-! The four open column weights restore the full torus weight after inserting all their seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Balance.Heat.Board (Double)
open Balance.Joint
open NonGaussian (betaChi)

variable (n : ℕ) (d a y : ℕ+)

def west (x : World d a y → Angular.Bits n) : Spins n d y :=
  (flatten n d y).symm (x ∘ left d a y)

def east (x : World d a y → Angular.Bits n) : Spins n a y :=
  (flatten n a y).symm (x ∘ right d a y)

theorem west_product (x : World d a y → Angular.Bits n) :
    (∏ p, localWeight n x (left d a y p)) =
      cost n d y (west n d a y x) *
        ∏ t : Bool, ∏ z, Double.bond n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z))) := by
  have hcost : cost n d y (west n d a y x) =
      ∏ t : Bool, Column.Layer.weight n d y (fun p => x (left d a y (t,p))) := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  rw [hcost,Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact slice (m := d) (y := y) x (fun p => left d a y (t,p))
    (fun z => right d a y (t,0,z)) (fun _ h => inside_left d a y t h)
    (next_left d a y t) (fun p => by rcases p with ⟨i,z⟩; simp only [left,Prod.mk_add_mk,add_zero])

theorem east_product (x : World d a y → Angular.Bits n) :
    (∏ p, localWeight n x (right d a y p)) =
      cost n a y (east n d a y x) *
        ∏ t : Bool, ∏ z, Double.bond n (x (right d a y (t,-1,z))) (x (left d a y (!t,0,z))) := by
  have hcost : cost n a y (east n d a y x) =
      ∏ t : Bool, Column.Layer.weight n a y (fun p => x (right d a y (t,p))) := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  rw [hcost,Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact slice (m := a) (y := y) x (fun p => right d a y (t,p))
    (fun z => left d a y (!t,0,z)) (fun _ h => inside_right d a y t h)
    (next_right d a y t) (fun p => by rcases p with ⟨i,z⟩; simp only [right,Prod.mk_add_mk,add_zero])

theorem restored (x : World d a y → Angular.Bits n) :
    Balance.Heat.Board.Space.flatWeight n (length (alternate d a)) y x =
      cost n d y (west n d a y x) * cost n a y (east n d a y x) *
        Kernel.vertical betaChi (Angular.canonical n) (x ∘ left d a y ∘ pin d y)
          (x ∘ right d a y ∘ pin a y ∘ mate y) := by
  rw [← local_product,← (layout d a y).prod_comp (localWeight n x),Fintype.prod_sum_type]
  simp only [layout_left,layout_right]
  rw [west_product,east_product,seam]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
