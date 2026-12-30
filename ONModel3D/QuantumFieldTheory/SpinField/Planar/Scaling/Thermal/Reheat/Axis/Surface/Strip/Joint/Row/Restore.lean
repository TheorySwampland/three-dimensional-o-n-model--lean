module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Column.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Pack
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! The four thermal columns and their seam bonds restore the weight of the entire rectangular section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

def localWeight (n : ℕ) {m y : ℕ+} (x : Flat.Layer n m y) (p : Strip.Flat.Section m y) : ℝ :=
  (Fintype.card (Angular.Bits n) : ℝ)⁻¹ * Strip.Board.Double.bond β n (x p) (x (p+(1,0))) *
    Strip.Board.Double.bond β n (x p) (x (p+(0,1)))

theorem local_product (n : ℕ) (m y : ℕ+) (x : Flat.Layer n m y) :
    (∏ p, localWeight β n x p) = Strip.Board.Space.flatWeight β n m y x := by
  rw [Strip.Board.Space.flatWeight,pow_two,Cycle.half_mul_half]
  simp only [localWeight,Strip.Board.Double.bond,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Flat.Layer,Fintype.card_fun,Nat.cast_pow,inv_pow,mul_assoc]

theorem slice {n : ℕ} {q m y : ℕ+} (x : Flat.Layer n q y)
    (f : Strip.Flat.Section m y → Strip.Flat.Section q y)
    (g : ZMod y.val → Strip.Flat.Section q y)
    (h₀ : ∀ i : ZMod m.val, i ≠ -1 → ∀ z, f (i,z)+(1,0) = f (i+1,z))
    (h₁ : ∀ z, f (-1,z)+(1,0) = g z)
    (hv : ∀ p, f p + (0,1) = f (p+(0,1))) :
    (∏ p, localWeight β n x (f p)) =
      Strip.Column.Layer.weight β n m y (x ∘ f) * ∏ z, Strip.Board.Double.bond β n (x (f (-1,z))) (x (g z)) := by
  have he : (∏ p, Strip.Board.Double.bond β n (x (f p)) (x (f p+(1,0)))) =
      (∏ i ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ z,
        Strip.Board.Double.bond β n (x (f (i,z))) (x (f (i+1,z)))) *
      ∏ z, Strip.Board.Double.bond β n (x (f (-1,z))) (x (g z)) := by
    rw [Fintype.prod_prod_type,← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (-1))]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [h₀ i (Finset.mem_erase.mp hi).1]
    · simp only [h₁]
  simp only [localWeight,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,he,hv]
  rw [Strip.Column.Layer.weight_eq_product]
  simp only [Flat.Layer,Fintype.card_fun,Nat.cast_pow,inv_pow,Strip.Board.Double.bond,Function.comp_apply]
  ring

def cost (n : ℕ) (m y : ℕ+) (x : Spins n m y) : ℝ :=
  Strip.Column.Layer.weight β n m y x.1 * Strip.Column.Layer.weight β n m y x.2

theorem seam (d a y : ℕ+) (n : ℕ) (x : World d a y → Angular.Bits n) :
    Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ left d a y ∘ pin d y)
        (x ∘ right d a y ∘ pin a y ∘ mate y) =
      (∏ t : Bool, ∏ z, Strip.Board.Double.bond β n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z)))) *
      (∏ t : Bool, ∏ z, Strip.Board.Double.bond β n (x (right d a y (t,-1,z))) (x (left d a y (!t,0,z)))) := by
  let bondAt (p : Rim y) :=
    Strip.Board.Double.bond β n (x (left d a y (pin d y p))) (x (right d a y (pin a y (mate y p))))
  let across (t : Bool) (z : ZMod y.val) :=
    Strip.Board.Double.bond β n (x (right d a y (t,-1,z))) (x (left d a y (!t,0,z)))
  have portZero (t : Bool) (z : ZMod y.val) : bondAt (t,0,z) = across (!t) z := by
    unfold bondAt across
    simp only [Bool.not_not]
    exact Strip.Board.Double.bond_comm β n _ _
  have portOne (t : Bool) (z : ZMod y.val) :
      bondAt (t,1,z) = Strip.Board.Double.bond β n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z))) := rfl
  change (∏ p, bondAt p) = _
  calc
    (∏ p, bondAt p) = ∏ t : Bool, ∏ j : Fin 2, ∏ z : ZMod y.val, bondAt (t,j,z) := by
      simp only [Fintype.prod_prod_type]
    _ = (∏ t : Bool, ∏ z : ZMod y.val, across (!t) z) *
        (∏ t : Bool, ∏ z, Strip.Board.Double.bond β n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z)))) := by
      rw [Finset.prod_comm, Fin.prod_univ_two]
      simp only [portZero, portOne]
    _ = _ := by
      rw [mul_comm]
      exact congrArg (_ * ·) (Equiv.prod_comp Equiv.boolNot (fun t => ∏ z, across t z))

variable (n : ℕ) (d a y : ℕ+)

theorem west_product (x : World d a y → Angular.Bits n) :
    (∏ p, localWeight β n x (left d a y p)) =
      cost β n d y (west n d a y x) *
        ∏ t : Bool, ∏ z, Strip.Board.Double.bond β n (x (left d a y (t,-1,z))) (x (right d a y (t,0,z))) := by
  have hcost : cost β n d y (west n d a y x) =
      ∏ t : Bool, Strip.Column.Layer.weight β n d y (fun p => x (left d a y (t,p))) := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  rw [hcost,Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact slice β (m := d) (y := y) x (fun p => left d a y (t,p))
    (fun z => right d a y (t,0,z)) (fun _ h => inside_left d a y t h)
    (next_left d a y t) (fun p => by rcases p with ⟨i,z⟩; simp only [left,Prod.mk_add_mk,add_zero])

theorem east_product (x : World d a y → Angular.Bits n) :
    (∏ p, localWeight β n x (right d a y p)) =
      cost β n a y (east n d a y x) *
        ∏ t : Bool, ∏ z, Strip.Board.Double.bond β n (x (right d a y (t,-1,z))) (x (left d a y (!t,0,z))) := by
  have hcost : cost β n a y (east n d a y x) =
      ∏ t : Bool, Strip.Column.Layer.weight β n a y (fun p => x (right d a y (t,p))) := by
    rw [Fintype.prod_bool,mul_comm]
    rfl
  rw [hcost,Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact slice β (m := a) (y := y) x (fun p => right d a y (t,p))
    (fun z => left d a y (!t,0,z)) (fun _ h => inside_right d a y t h)
    (next_right d a y t) (fun p => by rcases p with ⟨i,z⟩; simp only [right,Prod.mk_add_mk,add_zero])

theorem restored (x : World d a y → Angular.Bits n) :
    Strip.Board.Space.flatWeight β n (length (alternate d a)) y x =
      cost β n d y (west n d a y x) * cost β n a y (east n d a y x) *
        Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ left d a y ∘ pin d y)
          (x ∘ right d a y ∘ pin a y ∘ mate y) := by
  rw [← local_product,← (layout d a y).prod_comp (localWeight β n x),Fintype.prod_sum_type]
  simp only [layout_left,layout_right]
  rw [west_product,east_product,seam]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
