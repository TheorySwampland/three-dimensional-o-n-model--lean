module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Bracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use two frames at the same latitude, one before and one after
the short extension. The old tangent points away from the moving
side in the signed coordinates of the interior comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open Refined.Latitude (belt widths)
open scoped RealInnerProductSpace

structure Plan (e θ r h d q w : ℝ) : Prop where
  sign : e^2 = 1
  angle : θ ∈ belt
  radius : r ∈ widths
  arc : h ∈ Icc 0 1
  time : d ∈ Ioc 0 (q/100)
  length : 0 < q
  span : 1024*q ≤ w
  size : w ≤ 1/10^4

def thick (d q : ℝ) := 10^6*d*q
def drift (d q : ℝ) := 10*d/q
def along (y : Space) := -(y 2)

namespace Plan

variable {e θ r h d q w : ℝ} {y : Space} (p : Plan e θ r h d q w)

def old (p : Plan e θ r h d q w) := Pivot.backward (contact e p.sign θ r 0)
def fresh (p : Plan e θ r h d q w) := contact e p.sign θ r d

theorem axis (y : Space) : coord p.old y = -along y := by
  rw [coord,old,Pivot.backward_tangent,inner_neg_left,contact,seam_tangent]
  simp [northward,along]

theorem direct (y : Space) : coord p.fresh y = -northward (-d) y :=
  seam_tangent p.sign _ _ _

theorem visible : -(3/4:ℝ) ≤ p.old.base 0 ∧ -(3/4:ℝ) ≤ p.fresh.base 0 := by
  have hh : -(3/4:ℝ) ≤ cos (θ+e*r) := by
    linarith only [(abs_le.mp (seam_bounds p.sign p.angle p.radius).1).1]
  exact ⟨hh,hh⟩

theorem distance : ‖p.fresh.base-p.old.base‖ ≤ d := by
  have hp := p.time.1
  have he : ⟪p.old.base,p.fresh.base⟫ =
      cos (θ+e*r)^2 + cos d * sin (θ+e*r)^2 := by
    change ⟪(seamFrame p.sign (θ+e*r) (-0)).base,
      (seamFrame p.sign (θ+e*r) (-d)).base⟫ = _
    rw [seam_dot]
    simp only [altitude,east,neg_zero,sin_zero,cos_zero,one_mul,zero_mul,add_zero,
      seamFrame,Turn.frame,Turn.longitude,meridianFrame,triple_zero,triple_one,triple_two,cos_neg]
    ring
  have hi := chord p.old.norm_base p.fresh.norm_base
  rw [he] at hi
  apply (sq_le_sq₀ (norm_nonneg _) hp.le).mp
  linarith only [hi,mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := d))
    (sq_nonneg (sin (θ+e*r))),mul_le_of_le_one_right (sq_nonneg d)
    (show sin (θ+e*r)^2 ≤ 1 by
      linarith only [sin_sq_add_cos_sq (θ+e*r),sq_nonneg (cos (θ+e*r))]),
    sin_sq_add_cos_sq (θ+e*r)]

theorem nesting : p.fresh.disk (2*w) ⊆ p.old.disk (4*w) := by
  intro z hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ p.fresh.base _).trans_lt ?_
  linarith only [show ‖stereo z-p.fresh.base‖ < 2*w from hz,
    p.distance,p.time.2,p.span,p.length]

theorem shifted (hy : ‖y‖ = 1) : |coord p.fresh y-along y| ≤ 2*d := by
  have hd := p.time.1
  have hh : |1-cos d| ≤ d := by
    exact abs_le.mpr ⟨by linarith only [hd,cos_le_one d],by
      have ht : d ≤ 1 := by linarith only [p.time.2,p.size,p.span]
      linarith only [one_sub_sq_div_two_le_cos (x := d),hd,mul_le_of_le_one_right hd.le ht]⟩
  have hx (i : Fin 3) : |y i| ≤ 1 := (component _ i).trans_eq hy
  have he : coord p.fresh y-along y = (1-cos d)*y 2-sin d*y 1 := by
    rw [p.direct,northward,cos_neg,sin_neg,along]
    ring
  rw [he]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hx 2)).trans hh)
    ((mul_le_of_le_one_right (abs_nonneg _) (hx 1)).trans
      (by simpa only [abs_of_pos hd] using abs_sin_le_abs (x := d)))

theorem left_eq (y : Space) :
    p.old.score (bends e θ r).1 y = p.fresh.score (bends e θ r).1 y := by
  have hh : sin (θ+e*r) ≠ 0 := by linarith only [(seam_bounds p.sign p.angle p.radius).2]
  exact (seam_left p.sign (θ+e*r) (-0) y hh).trans (seam_left p.sign _ (-d) y hh).symm

theorem old_right (y : Space) :
    p.old.score (bend r) y = (altitude θ 0 y-cos r)/sin r := by
  have hi := seam_right p.sign θ r (-0) y (Refined.Latitude.widths_sin p.radius).ne'
  rw [neg_zero] at hi
  rw [old,contact,neg_zero]
  exact hi

theorem new_right (y : Space) :
    p.fresh.score (bend r) y = (altitude θ (-d) y-cos r)/sin r :=
  seam_right p.sign θ r (-d) y (Refined.Latitude.widths_sin p.radius).ne'

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
