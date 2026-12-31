module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Order.Color
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Embed the integer chart in the sup norm and give every site
a residue color independent of the chart size. Equal colors pay
for fortyfold separation of two equal boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Critical (mem_box_norm)
open Reflect.Trial (paint residue grade grade_distinct)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open scoped Classical

variable {x y : Site} {c d : ℝ} {R : ℕ}

def axis (c : ℝ) (x : Site) : Space := fun a => c * (x a:ℝ)

theorem axis_dist (hc : 0 < c) (x y : Site) :
    dist (axis c x) (axis c y) = c*dist x y := by
  have h (i) : dist (axis c x i) (axis c y i) = c * dist (x i) (y i) := by
    rw [Real.dist_eq,Int.dist_eq,axis,axis,← mul_sub,abs_mul,abs_of_pos hc]
  apply le_antisymm
  · refine (dist_pi_le_iff (mul_nonneg hc.le dist_nonneg)).mpr fun i => ?_
    rw [h]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) hc.le
  rw [← le_div_iff₀' hc]
  refine (dist_pi_le_iff (div_nonneg dist_nonneg hc.le)).mpr fun i => ?_
  rw [le_div_iff₀' hc,← h]
  exact dist_le_pi_dist _ _ _

theorem axis_mul (c : ℝ) (t : ℕ) (x : Site) : axis c (t • x) = axis (c*t) x := by
  funext j
  simp [axis,mul_assoc]

theorem lattice_gap (h : x ≠ y) : 1 ≤ dist x y := by
  by_contra! he
  apply h
  funext i
  have hi := (dist_le_pi_dist x y i).trans_lt he
  rw [Int.dist_eq,← Int.cast_sub,← Int.cast_abs] at hi
  have ht : |x i-y i| < (1:ℤ) := by exact_mod_cast hi
  rw [abs_lt] at ht
  omega

def colors (R : ℕ) := (80*R+1)^3

def color (R : ℕ) (x : Site) : ℕ :=
  (paint (80*R) fun a => residue (80*R) (x a)).val

theorem color_lt (R : ℕ) (x : Site) : color R x < colors R := by
  have he := (paint (80*R) fun a => residue (80*R) (x a)).isLt
  simpa only [color,colors,Fintype.card_fun,Fintype.card_fin] using he

theorem color_dist (h : x ≠ y) (he : color R x = color R y) :
    80*(R:ℝ) < dist x y := by
  obtain ⟨u,hu⟩ := (eventually_subset_box {x,y}).exists
  have hx : x ∈ box u := hu (by simp)
  have hy : y ∈ box u := hu (by simp)
  by_contra! hd
  have ht : x ∈ move y (box (80*R)) :=
    mem_move_box.mpr (by push_cast; exact hd)
  apply grade_distinct hy h.symm ht
  rw [Reflect.Trial.grade,Reflect.Trial.grade,ite_eq_left hx,ite_eq_left hy]
  exact congrArg (· + 1) he.symm

theorem color_apart (h : x ≠ y) (he : color R x = color R y) (hc : 0 < c) :
    40*R*(c+c) < dist (axis c x) (axis c y) := by
  rw [axis_dist hc]
  linarith only [mul_lt_mul_of_pos_left (color_dist h he) hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
