module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Panel.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer
import Mathlib.Tactic.Ring

/-! The stripe amplitude is the open angular layer in time-column
coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Scaling.Equator.Loop.Time.Light.Slab
open Balance Balance.Joint.Column
open Balance.Heat.Board (Double)
open Joint (residueFin)

private theorem stripe_expand {C : Type} [Fintype C] (m : ℕ+) (V : C → ℝ)
    (B E : C → C → ℝ) (f : C × C) (u v : Wire m C) :
    stripe m V B E f u v =
      (Fintype.card (Wire m C) : ℝ)⁻¹ * ∑ q : Wire m C,
        ((∏ i, V (q i)) * (∏ i, if i.val+1 < m.val then B (q i) (q (i+1)) else 1)) *
          E (q 0) f.1 * E (q (deep m)) f.2 *
          (∏ i, E (q i) (u i)) * ∏ i, E (q i) (v i) := by
  let e : Wire m C ≃ RectField m 1 C :=
    ⟨fun q i _ => q i, fun Q i => Q i 0, fun _ => rfl, fun Q => by
      funext i j
      apply congrArg (Q i)
      apply Fin.ext
      have hj := j.isLt
      change j.val < 1 at hj
      change 0 = j.val
      omega⟩
  unfold stripe rect
  rw [← Fintype.card_congr e]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hone (F : Fin (1 : ℕ+).val → ℝ) : (∏ j, F j) = F 0 := Fin.prod_univ_one F
  have hz : ¬ (0 : Fin (1 : ℕ+).val).val+1 < (1 : ℕ+).val := by
    change ¬ 1 < 1
    omega
  simp only [rectWeight, rectBulk, rectThrough, e, Equiv.coe_fn_mk, hone, ite_eq_right hz,
    Finset.prod_const_one, mul_one]

private theorem product_nonwrap (n : ℕ) (m b : ℕ+) (s : Flat.Layer n m b) :
    (∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod b.val,
      Double.bond n (s (a,y)) (s (a+1,y))) =
      ∏ i : Fin m.val, if i.val+1 < m.val then
        link b n (wire n m b s i) (wire n m b s (i+1)) else 1 := by
  let F (a : ZMod m.val) := ∏ y : ZMod b.val, Double.bond n (s (a,y)) (s (a+1,y))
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
    (∏ p : Flat.Section m b, Double.bond n (s p) (s (p+(0,1)))) =
      ∏ i : Fin m.val, verticalWeight b n (wire n m b s i) := by
  simp only [Fintype.prod_prod_type, Prod.mk_add_mk, add_zero, verticalWeight, wire_apply]
  exact ((residueFin m.val).symm.prod_comp
    (fun a => ∏ y, Double.bond n (s (a,y)) (s (a,y+1)))).symm

private theorem open_legs_eq (n : ℕ) (m b : ℕ+) (s : Flat.Layer n m b)
    (f : Layer.Face n b) :
    Heat.Board.Layer.legs n (s ∘ Layer.bind m b) f =
      leg b n (wire n m b s 0) (face n b f).1 *
        leg b n (wire n m b s (deep m)) (face n b f).2 := by
  simp only [leg, Heat.Board.Layer.legs]
  rw [Fintype.prod_prod_type, Fin.prod_univ_two]
  have h0 : (residueFin m.val).symm 0 = 0 := by
    change (↑(0 : ℕ) : ZMod m.val) = 0
    exact Nat.cast_zero
  simp only [Function.comp_apply, Layer.bind, wire_apply, residue_deep, h0,
    ite_true, Fin.reduceEq, ite_false]
  rfl

private theorem wire_legs_eq (n : ℕ) (m b : ℕ+) (s u : Flat.Layer n m b) :
    Heat.Board.Layer.legs n s u = ∏ i, leg b n (wire n m b s i) (wire n m b u i) := by
  simp only [leg, Heat.Board.Layer.legs]
  rw [Fintype.prod_prod_type]
  exact ((residueFin m.val).symm.prod_comp (fun a => ∏ y,
    Heat.Board.Layer.gram n (s (a,y)) (u (a,y)))).symm

set_option synthInstance.maxSize 1024 in
theorem stripe_eq (n : ℕ) (m b : ℕ+) (f : Layer.Face n b) (u v : Flat.Layer n m b) :
    Layer.layer n m b f u v =
      stripe m (verticalWeight b n) (link b n) (leg b n) (face n b f)
        (wire n m b u) (wire n m b v) := by
  rw [stripe_expand]
  unfold Layer.layer Heat.Board.Layer.layer
  simp only [Matrix.of_apply]
  let F : Fintype (Flat.Layer n m b) :=
    @Pi.instFintype (Flat.Section m b) (fun _ => Angular.Bits n)
      (fun x y => Classical.propDecidable (x = y)) inferInstance (fun _ => inferInstance)
  let : Fintype (Flat.Layer n m b) := F
  rw [← (wire n m b).sum_comp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) fun s _ => ?_
  rw [Layer.weight_eq_product, open_legs_eq, wire_legs_eq, wire_legs_eq]
  have hcard (G : Fintype (Flat.Layer n m b)) :
      @Fintype.card (Flat.Layer n m b) G = Fintype.card (Wire m (Column b n)) :=
    @Fintype.card_congr _ _ G inferInstance (wire n m b)
  rw [hcard]
  change ((Fintype.card (Wire m (Column b n)) : ℝ)⁻¹ *
      (∏ a ∈ Finset.univ.erase (-1), ∏ y, Double.bond n (s (a,y)) (s (a+1,y))) *
      (∏ p : Flat.Section m b, Double.bond n (s p) (s (p+(0,1))))) * _ * _ * _ = _
  rw [product_nonwrap, product_period]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
