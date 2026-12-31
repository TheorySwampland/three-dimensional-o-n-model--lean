module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the quarter-turned plane the lower hemisphere is exactly
a half-plane. The tangential projection loses at most a quadratic
error and the strip has quadratic normal height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Strong.Hinge (arc axial axial_chord)
open UniqueCFT.Geometry.Pulse (below)
open scoped RealInnerProductSpace

structure Strip (f : Frame) (R l : ℝ) : Prop where
  point : f.base = north
  normal : f.normal = triple 0 1 0
  size : R ∈ Ioc (0:ℝ) (1/10^80)
  width : l ∈ Ioc (0:ℝ) (R/4)
  gap : 10^15*R^2 ≤ l

def band (f : Frame) (R : ℝ) := {z : ℂ | ‖stereo z-f.base‖ ≤ R ∧
  |⟪f.normal,stereo z⟫| ≤ 6*R^2}

namespace Strip

variable {f : Frame} {R l : ℝ} {z : ℂ} (h : Strip f R l)
include h

theorem tangent (z : ℂ) :
    coord f (stereo z) = f.hand*(quarterTurn z).re * 4 / (4+‖z‖^2) := by
  rw [coord,Frame.tangent,h.point,h.normal,real_inner_smul_left,dot,
    Matrix.vec3_dotProduct,quarter_real]
  simp only [skew_zero,skew_one,skew_two,north,triple_zero,triple_one,triple_two,
    mul_zero,mul_one,zero_mul,sub_zero,zero_sub,zero_add,stereo_two]
  ring

theorem vertical (z : ℂ) : ⟪f.normal,stereo z⟫ = 4*z.re/(4+‖z‖^2) := by
  rw [h.normal,dot,Matrix.vec3_dotProduct]
  change 0*stereo z 0+1*stereo z 1+0*stereo z 2 = _
  simp [stereo_one]

theorem hemisphere (z : ℂ) : z ∈ arc f 0 ↔ quarterTurn z ∈ below 0 := by
  change 0 < f.score 0 (stereo z) ↔ (quarterTurn z).im < 0
  rw [Frame.score_eq,zero_mul,zero_sub,neg_pos,h.vertical,quarter_imag,
    div_lt_iff₀ (by positivity),zero_mul]
  constructor <;> intro he <;> linarith only [he]

theorem plane (hd : ‖stereo z-f.base‖ ≤ R) : ‖z‖ ≤ 2*R := by
  have hp := h.size.1
  have hh : f.base = (axial f).base := h.point
  have ht := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [hh,axial_chord,div_le_iff₀ (by positivity)] at ht
  have hi := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le
    (h.size.2.trans (by norm_num : (1:ℝ)/10^80 ≤ 1)) (n := 2)) (sq_nonneg ‖z‖)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*R)).mp
  linarith only [ht,hi,sq_nonneg R]

theorem error (hd : ‖stereo z-f.base‖ ≤ R) :
    |f.hand*(quarterTurn z).re - coord f (stereo z)| ≤ R^2 := by
  have hl := h.plane hd
  have hc : |f.hand*(quarterTurn z).re| ≤ 1 := by
    have hh : |f.hand| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,f.hh,one_pow]
    rw [abs_mul,quarter_real,abs_neg,hh,one_mul]
    exact (Complex.abs_im_le_norm z).trans (by linarith only [hl,h.size.2])
  have hv : f.hand*(quarterTurn z).re - coord f (stereo z) =
      f.hand*(quarterTurn z).re * ‖z‖^2 / (4+‖z‖^2) := by
    rw [h.tangent]
    field_simp
    ring
  rw [hv,abs_div,abs_mul,abs_of_nonneg (sq_nonneg ‖z‖),abs_of_pos (by positivity : 0 < 4+‖z‖^2),
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖),
    pow_le_pow_left₀ (norm_nonneg _) hl 2,mul_nonneg (sq_nonneg R) (sq_nonneg ‖z‖)]

theorem height (hz : z ∈ band f R) : |(quarterTurn z).im| < 100*R^2 := by
  have hp := h.size.1
  have hi := h.plane hz.1
  have hn : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith only [hi,h.size.2])
  have hh := hz.2
  rw [h.vertical,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by positivity : 0 < 4+‖z‖^2),div_le_iff₀ (by positivity)] at hh
  rw [quarter_imag]
  linarith only [hh,mul_le_mul_of_nonneg_left hn (sq_nonneg R),sq_pos_of_pos hp]

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
