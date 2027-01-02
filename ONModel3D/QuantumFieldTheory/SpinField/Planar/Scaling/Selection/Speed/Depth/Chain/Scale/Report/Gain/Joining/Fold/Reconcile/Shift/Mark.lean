module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding errors move a site only. Both the integer reference length and the color must be preserved before calibrating against a common parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {m : ℕ} {u v : Signal.Mark}

def move (z : Site) (u : Signal.Mark) : Signal.Mark := (z+u.1,u.2)

def Close (m : ℕ) (u v : Signal.Mark) : Prop :=
  u.2 = v.2 ∧ ‖u.1-v.1‖ ≤ 4*(width m:ℝ)

def Near (m : ℕ) (u v : Signal.Mark) : Prop :=
  u.2 = v.2 ∧ ‖u.1-v.1‖ ≤ 2*(width m:ℝ)

def middle (u v : Signal.Mark) : Signal.Mark :=
  (fun i => (u.1 i + v.1 i) / 2, u.2)

theorem Close.symm (h : Close m u v) : Close m v u :=
  ⟨h.1.symm,(norm_sub_rev ..).trans_le h.2⟩

private theorem middle_left (x y b : ℤ) (h : |x-y| ≤ 4*b) :
    |x-(x+y)/2| ≤ 2*b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  apply abs_le.mpr
  omega

theorem Close.left (h : Close m u v) : Near m u (middle u v) := by
  refine ⟨rfl,(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*(width m:ℝ))).mpr fun i => ?_⟩
  have hv := (norm_le_pi_norm (u.1-v.1) i).trans h.2
  simp only [middle,Pi.sub_apply,Int.norm_eq_abs] at hv ⊢
  have hh : |u.1 i-v.1 i| ≤ 4*(width m:ℤ) := by exact_mod_cast hv
  exact_mod_cast middle_left _ _ _ hh

theorem Close.right (h : Close m u v) : Near m v (middle u v) := by
  have he : middle v u = middle u v := Prod.ext
    (funext fun i => congrArg (· / (2:ℤ)) (add_comm (v.1 i) (u.1 i))) h.1.symm
  rw [← he]
  exact h.symm.left

/-- Each coordinate is the parent of the larger of the two child coordinates. -/
def common (m : ℕ) (u v : Signal.Mark) : Signal.Mark :=
  (fun i => max (u.1 i) (v.1 i) / (width m:ℤ),u.2.1 / width m,u.2.2)

theorem Near.symm (h : Near m u v) : Near m v u :=
  ⟨h.1.symm,(norm_sub_rev ..).trans_le h.2⟩

theorem Near.common_comm (h : Near m u v) : common m u v = common m v u := by
  refine Prod.ext (funext fun i => ?_) ?_
  · exact congrArg (· / (width m:ℤ)) (max_comm (u.1 i) (v.1 i))
  · exact congrArg (fun p : ℕ × Fin 2 => (p.1 / width m,p.2)) h.1

private theorem max_parent (x y b : ℤ) (hb : 0 < b) (h : |x-y| ≤ 2*b) :
    |x-b*(max x y / b)| ≤ 2*b := by
  have h₁ := Int.emod_nonneg (max x y) hb.ne'
  have h₂ := Int.emod_lt_of_pos (max x y) hb
  have h₃ := Int.emod_add_mul_ediv (max x y) b
  obtain ⟨h₄,h₅⟩ := abs_le.mp h
  apply abs_le.mpr
  omega

theorem Near.left (h : Near m u v) : ‖u.1-width m • (common m u v).1‖ ≤ 2*(width m:ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*(width m:ℝ))).mpr fun i => ?_
  have hv := (norm_le_pi_norm (u.1-v.1) i).trans h.2
  simp only [Pi.sub_apply,Int.norm_eq_abs] at hv
  simp only [common,Pi.sub_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Int.norm_eq_abs]
  have hh : |u.1 i-v.1 i| ≤ 2*(width m:ℤ) := by exact_mod_cast hv
  exact_mod_cast max_parent _ _ _ (Int.natCast_pos.mpr (width_pos m)) hh

theorem Near.right (h : Near m u v) : ‖v.1-width m • (common m u v).1‖ ≤ 2*(width m:ℝ) := by
  rw [h.common_comm]
  exact h.symm.left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
