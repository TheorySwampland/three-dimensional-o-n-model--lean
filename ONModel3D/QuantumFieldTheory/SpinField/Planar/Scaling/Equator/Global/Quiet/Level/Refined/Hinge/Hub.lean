module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Missing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Axis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify the physical unit-sphere contacts and the three signed meridian angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

open Biarc
open Tip (altitude east)
open scoped RealInnerProductSpace Pointwise

variable {a b m t w l e : ℝ} {x y : Space}

open Bow.Shoulder (axis axis_unit axis_dot)


theorem axes (ha : |a| ≤ w) (hb : |b| ≤ w) :
    ‖axis a 0-axis b 0‖ ≤ 1000000*w := by
  have he {d : ℝ} (hd : |d| ≤ w) : ‖axis d 0-axis 0 0‖ ≤ w := by
    rw [← sq_le_sq₀ (norm_nonneg _) ((abs_nonneg _).trans hd),
      norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      axis_unit,axis_unit,real_inner_comm (axis 0 0),axis_dot 0 0]
    have hs : axis d 0 0 = cos d := rfl
    simp only [altitude,cos_zero,sin_zero,hs]
    linarith only [cosine hd]
  have ht := dist_triangle (axis a 0) (axis 0 0) (axis b 0)
  rw [dist_comm (axis 0 0),dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
  linarith only [ht,he ha,he hb,(abs_nonneg _).trans ha]

theorem altitude_view (ht : θ ∈ belt) (hr : r ∈ widths) (d u : ℝ) (z : ℂ) :
    z ∈ Terminal.view θ r (Bow.cap (θ,r) d u) ↔ cos r < altitude d u (stereo z) := by
  have hs := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have he (w : ℂ) : Latitude.height d u w = altitude d u (stereo w) := by
    rw [altitude,east,stereo_zero,stereo_one,stereo_two,Latitude.height]
    ring
  change (∃ y ∈ Bow.cap (θ,r) d u, Level.orbit (θ,r) • y = z) ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [← he]
    exact hy
  intro hx
  refine ⟨(Level.orbit (θ,r))⁻¹ • z,?_,smul_inv_smul₀ hs.ne' z⟩
  change cos r < Latitude.height d u (orbit (θ,r) • (orbit (θ,r))⁻¹ • z)
  rwa [smul_inv_smul₀ hs.ne',he]

def endpoint (θ e r : ℝ) := (e*base θ r) • Bow.Fan.unit (π/2)

theorem project_end (ht : θ ∈ belt) (hr : r ∈ widths) (he : e^2 = 1) :
    stereo (orbit (θ,r) • endpoint θ e r) = tip r e := by
  let z := orbit (θ,r) • endpoint θ e r
  have hp : 0 < cos r+1 := by linarith only [Aim.cos_width hr]
  have ha : z.re = 0 := by
    simp only [z,endpoint,Complex.smul_re,Bow.Fan.unit,cos_pi_div_two,smul_zero]
  have hb : z.im = e*(2*sin r/(cos r+1)) := by
    simp only [z,endpoint,Complex.smul_im,Bow.Fan.unit,sin_pi_div_two,smul_eq_mul,mul_one]
    rw [mul_left_comm,scaled_base ht hr]
  have hm : 4+‖z‖^2 = 8/(cos r+1) := by
    rw [Complex.sq_norm,Complex.normSq_apply,ha,hb]
    field_simp
    rw [he]
    linarith only [sin_sq_add_cos_sq r]
  change stereo z = _
  apply space_ext
  · rw [stereo_zero,hm,show 4-‖z‖^2 = 8-8/(cos r+1) by linarith only [hm],
      tip,triple_zero]
    field_simp
    ring
  · rw [stereo_one,ha,tip,triple_one,mul_zero,zero_div]
  rw [stereo_two,hb,hm,tip,triple_two]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
