module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tangent coordinates at the junction put the centers of both
circles on the vertical axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Probe

variable {p N t θ : ℝ} {j : End} {z : ℂ}

def motion (p N t : ℝ) (z : ℂ) :=
  rotation (Circle.exp (angle p t)) (z - Front.point (N*t) (angle p t))

def piece (r : ℝ) (w : ℂ) : Prop := r * (w.re^2 + (w.im+r)^2 - r^2) < 0

def localSet (r s : ℝ) : Set ℂ :=
  {w | if w.re ≤ 0 then piece r w else piece s w}

theorem continuous_motion (p N t : ℝ) : Continuous (motion p N t) :=
  (rotation _).continuous.comp (continuous_id.sub continuous_const)

theorem motion_dist (p N t : ℝ) (w z : ℂ) :
    dist (motion p N t w) (motion p N t z) = dist w z := by
  rw [motion,motion,(rotation _).dist_map,dist_sub_right]

theorem motion_re (p N t : ℝ) (z : ℂ) :
    (motion p N t z).re = cos (angle p t) * (z.re - N*meet p t) -
      sin (angle p t) * (z.im - N*t*(cos (angle p t)-1)) := by
  simp only [motion,meet,Front.point,rotation_apply,Circle.coe_exp,
    Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Complex.sub_re,Complex.sub_im,mul_assoc]

theorem motion_im (p N t : ℝ) (z : ℂ) :
    (motion p N t z).im = cos (angle p t) * (z.im - N*t*(cos (angle p t)-1)) +
      sin (angle p t) * (z.re - N*meet p t) := by
  simp only [motion,meet,Front.point,rotation_apply,Circle.coe_exp,
    Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Complex.sub_re,Complex.sub_im,mul_assoc]

theorem motion_axis (p N t : ℝ) : motion p N t (axis N t) = axis N t := by
  apply Complex.ext
  · rw [motion_re]
    dsimp [axis,meet]
    ring
  rw [motion_im]
  dsimp [axis,meet]
  linarith only [congrArg (fun x => N*t*x) (sin_sq_add_cos_sq (angle p t))]

theorem motion_far (hp : Small p) (ht : t ∈ range p j) (N : ℝ) :
    motion p N t (far p N t) = axis N (other p t) := by
  have h₁ : (far p N t).re - N*meet p t = -(N*other p t)*sin (angle p t) := by
    dsimp [far]
    linarith only [congrArg (fun x => N*x) (horizontal_join hp ht)]
  have h₂ : (far p N t).im - N*t*(cos (angle p t)-1) = -(N*other p t)*cos (angle p t) := by
    dsimp [far]
    linarith only [congrArg (fun x => N*x) (vertical hp ht)]
  apply Complex.ext
  · rw [motion_re,h₁,h₂]
    dsimp [axis]
    ring
  rw [motion_im,h₁,h₂]
  dsimp [axis]
  linarith only [congrArg (fun x => N*other p t*x) (sin_sq_add_cos_sq (angle p t))]

theorem motion_root (p N t θ : ℝ) :
    motion p N t (Front.point (N*t) (angle p t-θ)) =
      Front.point (N*t) (-θ) := by
  apply Complex.ext
  · rw [motion_re]
    dsimp only [meet,Front.point]
    rw [sin_sub,cos_sub,sin_neg]
    linarith only [congrArg (fun x => N*t*sin θ*x) (sin_sq_add_cos_sq (angle p t))]
  rw [motion_im]
  dsimp only [meet,Front.point]
  rw [cos_sub,sin_sub,cos_neg]
  linarith only [congrArg (fun x => N*t*(cos θ-1)*x) (sin_sq_add_cos_sq (angle p t))]

theorem motion_piece {s : ℝ} {c : ℂ} (h : motion p N t c = axis N s) (z : ℂ) :
    piece (N*s) (motion p N t z) ↔
      (N*s) * ((z.re-c.re)^2 + (z.im-c.im)^2 - (N*s)^2) < 0 := by
  have he := congrArg (fun x => x^2) (motion_dist p N t z c)
  rw [h,dist_eq_norm,dist_eq_norm,Complex.sq_norm,Complex.sq_norm] at he
  simp only [Complex.normSq_apply,axis,Complex.sub_re,Complex.sub_im,sub_zero,
    sub_neg_eq_add,← sq] at he
  rw [piece,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
