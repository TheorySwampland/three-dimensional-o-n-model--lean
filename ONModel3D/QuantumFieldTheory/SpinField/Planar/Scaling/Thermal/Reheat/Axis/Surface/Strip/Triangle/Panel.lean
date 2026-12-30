module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Panel.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Interval
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Panel
import Mathlib.Tactic.Ring

/-! The reflected thermal strip has the flat norm and the actual open stripe amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Pressure.Thermal.Triangle
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance (reflected)
open Planar.Recovery.Plane.Balance.Joint
open scoped MatrixOrder Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Triangle renaming strip → stripBoard
open Planar.Recovery.Plane.Pressure.Thermal.Joint (residueFin)

private theorem strip_half (m L : ℕ+) (n : ℕ) (u : Flat.Layer n (2*m) L) :
    Kernel.half (β : ℝ) (Angular.canonical n) ((stripBoard m L).step 0) ((stripBoard m L).step 1) u =
      Kernel.half (β : ℝ) (Angular.canonical n) (·+(1,0)) (·+(0,1)) u := by
  let X := Strip.Flat.Section (2*m) L
  let e : Equiv.Perm X :=
    Equiv.prodCongrRight fun p => if m.val ≤ p.val then Equiv.addRight (-1) else Equiv.refl _
  have h0 : (stripBoard m L).step 0 = (·+(1,0)) := by
    funext x
    change (x.1+1,x.2) = (x.1+1,x.2+0)
    rw [add_zero]
  simp only [Kernel.half, h0, Finset.prod_mul_distrib]
  congr 1
  refine Fintype.prod_equiv e _ _ fun x => ?_
  by_cases hx : m.val ≤ x.1.val
  · have he : e x = (x.1,x.2-1) := by
      change (x.1,(if m.val ≤ x.1.val then Equiv.addRight (-1) else Equiv.refl _) x.2) = _
      rw [ite_eq_left hx]
      exact Prod.ext rfl (sub_eq_add_neg _ _).symm
    have hs : (stripBoard m L).step 1 x = (x.1,x.2-1) := by
      change (x.1,if decide (m.val≤x.1.val) then x.2-1 else x.2+1) = _
      rw [decide_eq_true hx]
      rfl
    rw [hs,he]
    have ht : ((x.1,x.2-1):X)+(0,1) = x := by
      exact Prod.ext (add_zero _) (sub_add_cancel _ _)
    rw [ht, Kernel.bond, Kernel.bond, real_inner_comm]
  · have he : e x = x := by
      change (x.1,(if m.val ≤ x.1.val then Equiv.addRight (-1) else Equiv.refl _) x.2) = _
      rw [ite_eq_right hx]
      rfl
    have hs : (stripBoard m L).step 1 x = x+(0,1) := by
      change (x.1,if decide (m.val≤x.1.val) then x.2-1 else x.2+1) = _
      rw [decide_eq_false hx]
      exact Prod.ext (add_zero _).symm rfl
    rw [he,hs]

theorem strip_transfer (m L : ℕ+) (n : ℕ) :
    Periodic.transfer β n ((stripBoard m L).step 0) ((stripBoard m L).step 1) = Strip.Flat.layer β n (2*m) L := by
  unfold Periodic.transfer Strip.Flat.layer Kernel.complexTransfer
  congr 1
  ext u v
  simp only [Kernel.transfer,strip_half]

theorem strip_norm (m L : ℕ+) (n : ℕ) :
    ‖reflected (Strip.Board.Double.layer β (stripBoard m L) n)‖ = ‖Strip.Flat.layer β n (2*m) L‖ :=
  (Strip.Board.Double.transfer_data β (stripBoard m L) n).2.1.trans (congrArg norm (strip_transfer β m L n))

theorem column_norm (n : ℕ) (m L : ℕ+) :
    ‖reflected (Strip.Column.Layer.layer β n m L)‖ = ‖Strip.Flat.layer β n (2*m) L‖ := by
  rw [strip_reflected,Layer.norm_reindex,strip_norm]

private theorem product_nonwrap (n : ℕ) (m b : ℕ+) (s : Flat.Layer n m b) :
    (∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod b.val,
      Strip.Board.Double.bond β n (s (a,y)) (s (a+1,y))) =
      ∏ i : Fin m.val, if i.val+1 < m.val then
        link β b n (wire n m b s i) (wire n m b s (i+1)) else 1 := by
  let F (a : ZMod m.val) := ∏ y : ZMod b.val, Strip.Board.Double.bond β n (s (a,y)) (s (a+1,y))
  have hfilter : (Finset.univ.erase (-1) : Finset (ZMod m.val)) =
      Finset.univ.filter (· ≠ -1) := by
    ext a
    simp
  change (∏ a ∈ Finset.univ.erase (-1), F a) = _
  rw [hfilter, Finset.prod_filter]
  rw [← (residueFin m.val).symm.prod_comp (fun a => if a ≠ -1 then F a else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i.val+1 < m.val
  · rw [ite_eq_left h, ite_eq_left ((residue_ne_last m i).mpr h)]
    simp only [F, link, wire_apply, residue_next m i h]
  rw [ite_eq_right h, ite_eq_right (mt (residue_ne_last m i).mp h)]

private theorem product_period (n : ℕ) (m b : ℕ+) (s : Flat.Layer n m b) :
    (∏ p : Strip.Flat.Section m b, Strip.Board.Double.bond β n (s p) (s (p+(0,1)))) =
      ∏ i : Fin m.val, verticalWeight β b n (wire n m b s i) := by
  simp only [Fintype.prod_prod_type, Prod.mk_add_mk, add_zero, verticalWeight, wire_apply]
  exact ((residueFin m.val).symm.prod_comp
    (fun a => ∏ y, Strip.Board.Double.bond β n (s (a,y)) (s (a,y+1)))).symm

private theorem open_legs_eq (n : ℕ) (m b : ℕ+) (s : Flat.Layer n m b)
    (f : Planar.Recovery.Plane.Balance.Joint.Column.Layer.Face n b) :
    Strip.Board.Layer.legs β n (s ∘ Planar.Recovery.Plane.Balance.Joint.Column.Layer.bind m b) f =
      leg β b n (wire n m b s 0) (face n b f).1 *
        leg β b n (wire n m b s (deep m)) (face n b f).2 := by
  simp only [leg, Strip.Board.Layer.legs]
  rw [Fintype.prod_prod_type, Fin.prod_univ_two]
  have h0 : (residueFin m.val).symm 0 = 0 := by
    change (↑(0 : ℕ) : ZMod m.val) = 0
    exact Nat.cast_zero
  simp only [Function.comp_apply, Planar.Recovery.Plane.Balance.Joint.Column.Layer.bind, wire_apply, residue_deep, h0,
    ite_true, Fin.reduceEq, ite_false]
  rfl

private theorem wire_legs_eq (n : ℕ) (m b : ℕ+) (s u : Flat.Layer n m b) :
    Strip.Board.Layer.legs β n s u = ∏ i, leg β b n (wire n m b s i) (wire n m b u i) := by
  simp only [leg, Strip.Board.Layer.legs]
  rw [Fintype.prod_prod_type]
  exact ((residueFin m.val).symm.prod_comp (fun a => ∏ y,
    Strip.Board.Layer.gram β n (s (a,y)) (u (a,y)))).symm

set_option synthInstance.maxSize 1024 in
theorem stripe_eq (n : ℕ) (m b : ℕ+) (f : Planar.Recovery.Plane.Balance.Joint.Column.Layer.Face n b) (u v : Flat.Layer n m b) :
    Strip.Column.Layer.layer β n m b f u v =
      stripe m (verticalWeight β b n) (link β b n) (leg β b n) (face n b f)
        (wire n m b u) (wire n m b v) := by
  rw [stripe_expand]
  unfold Strip.Column.Layer.layer Planar.Recovery.Plane.Balance.Heat.Board.Layer.layer
  simp only [Matrix.of_apply]
  let F : Fintype (Flat.Layer n m b) :=
    @Pi.instFintype (Strip.Flat.Section m b) (fun _ => Angular.Bits n)
      (fun x y => Classical.propDecidable (x = y)) inferInstance (fun _ => inferInstance)
  let : Fintype (Flat.Layer n m b) := F
  rw [← (wire n m b).sum_comp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) fun s _ => ?_
  rw [Strip.Column.Layer.weight_eq_product, open_legs_eq, wire_legs_eq, wire_legs_eq]
  have hcard (G : Fintype (Flat.Layer n m b)) :
      @Fintype.card (Flat.Layer n m b) G = Fintype.card (Wire m (Column b n)) :=
    @Fintype.card_congr _ _ G inferInstance (wire n m b)
  rw [hcard]
  change ((Fintype.card (Wire m (Column b n)) : ℝ)⁻¹ *
      (∏ a ∈ Finset.univ.erase (-1), ∏ y, Strip.Board.Double.bond β n (s (a,y)) (s (a+1,y))) *
      (∏ p : Strip.Flat.Section m b, Strip.Board.Double.bond β n (s p) (s (p+(0,1))))) * _ * _ * _ = _
  rw [product_nonwrap, product_period]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle
end
