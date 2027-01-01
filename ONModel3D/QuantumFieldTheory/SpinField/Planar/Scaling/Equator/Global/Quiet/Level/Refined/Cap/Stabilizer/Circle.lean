module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Hemisphere
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A centered inversion pulls back each disk of the pencils to a disk with an explicit center and radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open Corner (circle flip)
open EuclideanGeometry (inversion)
open Refined.Congruence (Coordinate Ruler Pencil OpenChart)
open Refined.Cell (envelope)
open scoped Topology

variable {p w x y z : ℂ} {r t b u s : ℝ}

theorem inverse (p : ℂ) (r : ℝ) : circle p r = inversion p r := by
  funext z
  rw [circle,Corner.flip_eq,smul_smul,inversion,dist_eq_norm,div_pow,div_eq_mul_inv,
    vsub_eq_sub,vadd_eq_add,add_comm]

def power (p w : ℂ) (b : ℝ) := dist w p ^ 2 - b ^ 2

def center (p : ℂ) (r : ℝ) (w : ℂ) (b : ℝ) :=
  p + (r^2 / power p w b) • (w-p)

def size (p : ℂ) (r : ℝ) (w : ℂ) (b : ℝ) := r^2 / power p w b * b

theorem power_pos (hb : 0 < b) (hw : b < dist w p) : 0 < power p w b :=
  sub_pos.mpr (pow_lt_pow_left₀ hw hb.le two_ne_zero)

theorem pull (hr : 0 < r) (hb : 0 < b) (hw : b < dist w p) (z : ℂ) :
    circle p r z ∈ ball w b ↔ z ∈ ball (center p r w b) (size p r w b) := by
  have hp := sq_pos_of_pos hr
  have hd := power_pos hb hw
  let a := (r^2)⁻¹ • (w-p)
  have he : ‖a‖ = dist w p/r^2 := by
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_eq_div,dist_eq_norm]
  have ha : b/r^2 < ‖a‖ := by rw [he]; exact div_lt_div_of_pos_right hw hp
  have hf : circle p r z ∈ ball w b ↔ Corner.flip (z-p) ∈ ball a (b/r^2) := by
    rw [mem_ball,mem_ball,lt_div_iff₀' hp,dist_eq_norm,dist_eq_norm,
      ← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub,
      show r^2 • a = w-p from smul_inv_smul₀ hp.ne' (w-p),
      circle,show p+r^2 • Corner.flip (z-p)-w = r^2 • Corner.flip (z-p)-(w-p) by abel]
  rw [hf,Corner.flip_ball (div_pos hb hp) ha]
  have hk : ‖a‖^2 - (b/r^2)^2 = power p w b/(r^2)^2 := by
    rw [he,div_pow,div_pow,← sub_div,power]
  have hh : (power p w b/(r^2)^2)⁻¹ • a = (r^2 / power p w b) • (w-p) := by
    unfold a
    rw [smul_smul]
    congr 1
    field_simp
  have ht : b/r^2/(power p w b/(r^2)^2) = size p r w b := by
    unfold size
    field_simp
  rw [hk,hh,ht,center,mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,sub_sub]

theorem image_ball (hr : 0 < r) (hb : 0 < b) (hw : b < dist w p) :
    circle p r '' ball w b = ball (center p r w b) (size p r w b) := by
  have hi : Function.Involutive (circle p r) := Disk.circle_twice p hr
  rw [hi.image_eq_preimage_symm]
  exact Set.ext fun z => pull hr hb hw z

theorem stable (hr : 0 < r) (hb : 0 < b) (he : r^2 + b^2 = dist w p^2) :
    circle p r '' ball w b = ball w b := by
  have hw : b < dist w p := (sq_lt_sq₀ hb.le dist_nonneg).mp
    (by linarith only [he,sq_pos_of_pos hr])
  have hk : power p w b = r^2 := by rw [power,← he,add_sub_cancel_right]
  rw [image_ball hr hb hw,center,size,hk,div_self (sq_pos_of_pos hr).ne',
    one_smul,add_sub_cancel,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
