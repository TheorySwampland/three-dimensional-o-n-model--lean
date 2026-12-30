module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Square.Edge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Square
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Identify the finite angular partition with the sewn square contraction at each temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle

open Filter StatisticalMechanics PhaseDiagram
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Pressure.Thermal
open Planar.Recovery.Plane.Pressure.Thermal.Seam
open Planar.Recovery.Plane.Pressure.Thermal.Triangle
open Planar.Recovery.Plane.Pressure.Thermal.Triangle renaming Field → squareField
open scoped Matrix.Norms.L2Operator Topology

open Planar.Recovery.Plane.Balance.Heat.Board

variable (β : Length.Band)

def verticalWeight (L : ℕ+) (n : ℕ) (q : Column L n) : ℝ :=
  ∏ y, Strip.Board.Double.bond β n (q y) (q (y+1))

def link (L : ℕ+) (n : ℕ) (q r : Column L n) : ℝ :=
  ∏ y, Strip.Board.Double.bond β n (q y) (r y)

def leg (L : ℕ+) (n : ℕ) (q r : Column L n) : ℝ :=
  Strip.Board.Layer.legs β n q r

theorem leg_sum (L : ℕ+) (n : ℕ) (q r : Column L n) :
    (∑ w, leg β L n q w * leg β L n r w) = link β L n q r := by
  refine (Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
    (fun _ _ => rfl)).trans (Strip.Board.Layer.legs_eq β n q r)

variable {m L : ℕ+} {n : ℕ}

def edgeColumn (s : Point m L → Angular.Bits n) (b : Fin 2) (i j : Fin m.val)
    (k : Fin 3) : ℝ :=
  ∏ t, let e := ((t,squareSite m b i j),k)
    Strip.Board.Double.bond β n (s ((graph m L).start e)) (s ((graph m L).stop e))

theorem edgeColumn_time (s : Point m L → Angular.Bits n) (b : Fin 2)
    (i j : Fin m.val) :
    edgeColumn β s b i j 0 = verticalWeight β L n (siteColumn s b i j) := by
  unfold edgeColumn verticalWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  let e : Edge m L := ((t,squareSite m b i j),0)
  have he : e ∉ vertical (shape m) L := by
    intro h
    obtain ⟨k,hk,_⟩ := mem_vertical.mp h
    exact k.succ_ne_zero hk.symm
  change Strip.Board.Double.bond β n (s ((graph m L).start e)) (s ((graph m L).stop e)) = _
  rw [(off_cut e he).1, (off_cut e he).2]
  rfl

private theorem edgeColumn_inside (s : Point m L → Angular.Bits n) (b : Fin 2)
    (i j : Fin m.val) (k : Fin 2) (h : (squareSite m b i j).coord k + 1 < m.val) :
    edgeColumn β s b i j k.succ =
      ∏ t, Strip.Board.Double.bond β n (s (t,squareSite m b i j))
        (s (t,(Gluing.flat (shape m)).step k (squareSite m b i j))) := by
  unfold edgeColumn
  refine Finset.prod_congr rfl fun t _ => ?_
  let e : Edge m L := ((t,squareSite m b i j),k.succ)
  have he : e ∉ vertical (shape m) L := by
    intro he
    obtain ⟨a,ha,hb⟩ := mem_vertical.mp he
    have hka : k = a := Fin.succ_inj.mp ha
    subst a
    exact (not_le.mpr h) hb
  change Strip.Board.Double.bond β n (s ((graph m L).start e)) (s ((graph m L).stop e)) = _
  rw [(off_cut e he).1, (off_cut e he).2]
  fin_cases k <;> rfl

private theorem edgeColumn_wall (s : Point m L → Angular.Bits n) (b : Fin 2)
    (i j : Fin m.val) (k : Fin 2) (h : m.val ≤ (squareSite m b i j).coord k + 1) :
    let v := (squareSite m b i j).coord (other k)
    edgeColumn β s b i j k.succ =
      link β L n (fun t => s (t,position m b k 0 0 v))
        (fun t => s (t,position m b k 1 0 v)) := by
  dsimp only [edgeColumn,link]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [(on_cut (t,squareSite m b i j) k h).1, (on_cut (t,squareSite m b i j) k h).2]
  rfl

theorem edgeColumn_x (s : Point m L → Angular.Bits n) (b : Fin 2) (i j : Fin m.val) :
    edgeColumn β s b i j 1 =
      (if i.val+1 < m.val then link β L n (siteColumn s b i j) (siteColumn s b (i+1) j) else 1) *
      (if i = deep m then
        if b = 0 then link β L n (siteColumn s 0 (deep m) j) (siteColumn s 1 (deep m) j)
        else link β L n (siteColumn s 0 0 j) (siteColumn s 0 j 0)
      else 1) := by
  by_cases hi : i.val+1 < m.val
  · have hd := fun h => (deep_iff m i).mp h hi
    rw [ite_eq_left hi, ite_eq_right hd, mul_one]
    have h : (squareSite m b i j).coord 0 + 1 < m.val := by
      change (i.val : ℤ) + 1 < m.val
      exact_mod_cast hi
    change edgeColumn β s b i j (Fin.succ (0 : Fin 2)) = _
    rw [edgeColumn_inside β s b i j 0 h, squareSite_step₀ m b i j hi]
    rfl
  have hd := (deep_iff m i).mpr hi
  rw [ite_eq_right hi, ite_eq_left hd, one_mul]
  have h : m.val ≤ (squareSite m b i j).coord 0 + 1 := by
    change (m.val : ℤ) ≤ (i.val : ℤ) + 1
    exact_mod_cast Nat.le_of_not_gt hi
  calc
    _ = link β L n (fun t => s (t,position m b 0 0 0 j.val))
        (fun t => s (t,position m b 0 1 0 j.val)) := edgeColumn_wall β s b i j 0 h
    _ = _ := by
      simp only [position_wall]
      fin_cases b <;> rfl

theorem edgeColumn_y (s : Point m L → Angular.Bits n) (b : Fin 2) (i j : Fin m.val) :
    edgeColumn β s b i j 2 =
      (if j.val+1 < m.val then link β L n (siteColumn s b i j) (siteColumn s b i (j+1)) else 1) *
      (if j = deep m then
        if b = 0 then link β L n (siteColumn s 0 i (deep m)) (siteColumn s 1 i (deep m))
        else link β L n (siteColumn s 1 0 i) (siteColumn s 1 i 0)
      else 1) := by
  by_cases hj : j.val+1 < m.val
  · have hd := fun h => (deep_iff m j).mp h hj
    rw [ite_eq_left hj, ite_eq_right hd, mul_one]
    have h : (squareSite m b i j).coord 1 + 1 < m.val := by
      change (j.val : ℤ) + 1 < m.val
      exact_mod_cast hj
    change edgeColumn β s b i j (Fin.succ (1 : Fin 2)) = _
    rw [edgeColumn_inside β s b i j 1 h, squareSite_step₁ m b i j hj]
    rfl
  have hd := (deep_iff m j).mpr hj
  rw [ite_eq_right hj, ite_eq_left hd, one_mul]
  have h : m.val ≤ (squareSite m b i j).coord 1 + 1 := by
    change (m.val : ℤ) ≤ (j.val : ℤ) + 1
    exact_mod_cast Nat.le_of_not_gt hj
  calc
    _ = link β L n (fun t => s (t,position m b 1 0 0 i.val))
        (fun t => s (t,position m b 1 1 0 i.val)) := edgeColumn_wall β s b i j 1 h
    _ = _ := by
      simp only [position_wall]
      fin_cases b <;> rfl

private theorem weight_prod {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) :
    Periodic.weight β (graph m L) Finset.univ (XY.points (Point m L) (Angular.canonical n ∘ s)) =
      ∏ e : Edge m L, Strip.Board.Double.bond β n (s ((graph m L).start e)) (s ((graph m L).stop e)) := by
  rw [Periodic.weight_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun e _ => ?_
  change Real.exp ((β : ℝ) * XY.re
    (XY.point (Angular.canonical n (s ((graph m L).start e))) /
      XY.point (Angular.canonical n (s ((graph m L).stop e))))) = _
  rw [← XY.inner_eq, Strip.Board.Double.bond, Kernel.bond]

private theorem x_weight {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) (b : Fin 2) :
    (∏ i, ∏ j, edgeColumn β s b i j 1) =
      through m (link β L n) (siteColumn s b) *
        ∏ j, if b = 0 then link β L n (siteColumn s 0 (deep m) j) (siteColumn s 1 (deep m) j)
          else link β L n (siteColumn s 0 0 j) (siteColumn s 0 j 0) := by
  simp only [edgeColumn_x, Finset.prod_mul_distrib, through]
  rw [prod_wall_left]

private theorem y_weight {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) (b : Fin 2) :
    (∏ i, ∏ j, edgeColumn β s b i j 2) =
      through m (link β L n) (turn m (siteColumn s b)) *
        ∏ i, if b = 0 then link β L n (siteColumn s 0 i (deep m)) (siteColumn s 1 i (deep m))
          else link β L n (siteColumn s 1 0 i) (siteColumn s 1 i 0) := by
  simp only [edgeColumn_y, Finset.prod_mul_distrib, through, turn]
  exact congrArg₂ (· * ·) Finset.prod_comm (prod_wall_right m _)

theorem weight_eq_sewn {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) :
    Periodic.weight β (graph m L) Finset.univ (XY.points (Point m L) (Angular.canonical n ∘ s)) =
      sewn m (verticalWeight β L n) (link β L n) (spinEquiv m L n s).1 (spinEquiv m L n s).2 := by
  rw [weight_prod, ← (edgeIndex m L).prod_comp]
  simp only [Fintype.prod_prod_type]
  change (∏ k : Fin 3, ∏ b : Fin 2, ∏ i, ∏ j, edgeColumn β s b i j k) =
    sewn m (verticalWeight β L n) (link β L n) (siteColumn s 0) (siteColumn s 1)
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, edgeColumn_time, x_weight, y_weight,
    ite_true, Fin.reduceEq, ite_false, sewn, bulk]
  ring

set_option synthInstance.maxSize 1024 in
theorem canonicalPartition_eq_board (m L : ℕ+) (n : ℕ) :
    canonicalPartition β (graph m L) n Finset.univ = board m (verticalWeight β L n) (link β L n) := by
  let : Fintype (Point m L → Angular.Bits n) :=
    @Pi.instFintype (Point m L) (fun _ => Angular.Bits n)
      (fun x y => Classical.propDecidable (x = y)) inferInstance (fun _ => inferInstance)
  unfold canonicalPartition board
  rw [Fintype.card_congr (spinEquiv m L n), Fintype.card_prod, Nat.cast_mul, mul_inv_rev, pow_two]
  congr 1
  calc
    _ = ∑ w : squareField m (Column L n) × squareField m (Column L n),
        sewn m (verticalWeight β L n) (link β L n) w.1 w.2 :=
      Fintype.sum_equiv (spinEquiv m L n) _ _ (weight_eq_sewn β)
    _ = _ := Fintype.sum_prod_type
      (fun w : squareField m (Column L n) × squareField m (Column L n) =>
        sewn m (verticalWeight β L n) (link β L n) w.1 w.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle
end
