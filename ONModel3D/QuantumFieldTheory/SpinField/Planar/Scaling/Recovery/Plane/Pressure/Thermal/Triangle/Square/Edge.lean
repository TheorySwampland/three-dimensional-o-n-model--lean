module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Square.Site
import Mathlib.Tactic.FinCases

/-! Separate the time, interior, and sewing edges of the triangular graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab
open Seam

variable {m L : ℕ+} {n : ℕ}

def siteColumn (s : Point m L → Angular.Bits n) (b : Fin 2) (i j : Fin m.val) : Column L n :=
  fun t => s (t,squareSite m b i j)

def edgeColumn (s : Point m L → Angular.Bits n) (b : Fin 2) (i j : Fin m.val)
    (k : Fin 3) : ℝ :=
  ∏ t, let e := ((t,squareSite m b i j),k)
    Double.bond n (s ((graph m L).start e)) (s ((graph m L).stop e))

theorem edgeColumn_time (s : Point m L → Angular.Bits n) (b : Fin 2)
    (i j : Fin m.val) :
    edgeColumn s b i j 0 = verticalWeight L n (siteColumn s b i j) := by
  unfold edgeColumn verticalWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  let e : Edge m L := ((t,squareSite m b i j),0)
  have he : e ∉ vertical (shape m) L := by
    intro h
    obtain ⟨k,hk,_⟩ := mem_vertical.mp h
    exact k.succ_ne_zero hk.symm
  change Double.bond n (s ((graph m L).start e)) (s ((graph m L).stop e)) = _
  rw [(off_cut e he).1, (off_cut e he).2]
  rfl

private theorem edgeColumn_inside (s : Point m L → Angular.Bits n) (b : Fin 2)
    (i j : Fin m.val) (k : Fin 2) (h : (squareSite m b i j).coord k + 1 < m.val) :
    edgeColumn s b i j k.succ =
      ∏ t, Double.bond n (s (t,squareSite m b i j))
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
  change Double.bond n (s ((graph m L).start e)) (s ((graph m L).stop e)) = _
  rw [(off_cut e he).1, (off_cut e he).2]
  fin_cases k <;> rfl

private theorem edgeColumn_wall (s : Point m L → Angular.Bits n) (b : Fin 2)
    (i j : Fin m.val) (k : Fin 2) (h : m.val ≤ (squareSite m b i j).coord k + 1) :
    let v := (squareSite m b i j).coord (other k)
    edgeColumn s b i j k.succ =
      link L n (fun t => s (t,position m b k 0 0 v))
        (fun t => s (t,position m b k 1 0 v)) := by
  dsimp only [edgeColumn,link]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [(on_cut (t,squareSite m b i j) k h).1, (on_cut (t,squareSite m b i j) k h).2]
  rfl

theorem deep_iff (m : ℕ+) (i : Fin m.val) : i = deep m ↔ ¬ i.val+1 < m.val := by
  have hi := i.isLt
  have hm := m.pos
  rw [Fin.ext_iff]
  change i.val = m.val-1 ↔ _
  omega

theorem edgeColumn_x (s : Point m L → Angular.Bits n) (b : Fin 2) (i j : Fin m.val) :
    edgeColumn s b i j 1 =
      (if i.val+1 < m.val then link L n (siteColumn s b i j) (siteColumn s b (i+1) j) else 1) *
      (if i = deep m then
        if b = 0 then link L n (siteColumn s 0 (deep m) j) (siteColumn s 1 (deep m) j)
        else link L n (siteColumn s 0 0 j) (siteColumn s 0 j 0)
      else 1) := by
  by_cases hi : i.val+1 < m.val
  · have hd := fun h => (deep_iff m i).mp h hi
    rw [ite_eq_left hi, ite_eq_right hd, mul_one]
    have h : (squareSite m b i j).coord 0 + 1 < m.val := by
      change (i.val : ℤ) + 1 < m.val
      exact_mod_cast hi
    change edgeColumn s b i j (Fin.succ (0 : Fin 2)) = _
    rw [edgeColumn_inside s b i j 0 h, squareSite_step₀ m b i j hi]
    rfl
  have hd := (deep_iff m i).mpr hi
  rw [ite_eq_right hi, ite_eq_left hd, one_mul]
  have h : m.val ≤ (squareSite m b i j).coord 0 + 1 := by
    change (m.val : ℤ) ≤ (i.val : ℤ) + 1
    exact_mod_cast Nat.le_of_not_gt hi
  calc
    _ = link L n (fun t => s (t,position m b 0 0 0 j.val))
        (fun t => s (t,position m b 0 1 0 j.val)) := edgeColumn_wall s b i j 0 h
    _ = _ := by
      simp only [position_wall]
      fin_cases b <;> rfl

theorem edgeColumn_y (s : Point m L → Angular.Bits n) (b : Fin 2) (i j : Fin m.val) :
    edgeColumn s b i j 2 =
      (if j.val+1 < m.val then link L n (siteColumn s b i j) (siteColumn s b i (j+1)) else 1) *
      (if j = deep m then
        if b = 0 then link L n (siteColumn s 0 i (deep m)) (siteColumn s 1 i (deep m))
        else link L n (siteColumn s 1 0 i) (siteColumn s 1 i 0)
      else 1) := by
  by_cases hj : j.val+1 < m.val
  · have hd := fun h => (deep_iff m j).mp h hj
    rw [ite_eq_left hj, ite_eq_right hd, mul_one]
    have h : (squareSite m b i j).coord 1 + 1 < m.val := by
      change (j.val : ℤ) + 1 < m.val
      exact_mod_cast hj
    change edgeColumn s b i j (Fin.succ (1 : Fin 2)) = _
    rw [edgeColumn_inside s b i j 1 h, squareSite_step₁ m b i j hj]
    rfl
  have hd := (deep_iff m j).mpr hj
  rw [ite_eq_right hj, ite_eq_left hd, one_mul]
  have h : m.val ≤ (squareSite m b i j).coord 1 + 1 := by
    change (m.val : ℤ) ≤ (j.val : ℤ) + 1
    exact_mod_cast Nat.le_of_not_gt hj
  calc
    _ = link L n (fun t => s (t,position m b 1 0 0 i.val))
        (fun t => s (t,position m b 1 1 0 i.val)) := edgeColumn_wall s b i j 1 h
    _ = _ := by
      simp only [position_wall]
      fin_cases b <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
