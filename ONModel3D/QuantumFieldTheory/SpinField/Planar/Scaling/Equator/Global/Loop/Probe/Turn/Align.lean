module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Disk
public import UniqueCFT.Entropy.Loop.CapPoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-! Put the current endpoint at the origin along its upper tangent.
The entire history then lies under the same straight tube and the
same quadratic addition, for every angle in the short sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.ArcLoop
open Front

variable {N L d r u v φ : ℝ} {z : ℂ}

def pivot (u : ℝ) := Circle.exp (-(π/2)-u)

def align (d r u : ℝ) (z : ℂ) :=
  rotation (pivot u) z + ((d-r:ℝ):ℂ)*Complex.I

theorem align_add (d r u : ℝ) (a : Circle) (z x : ℂ) :
    align d r u (z + rotation a x) = align d r u z + rotation (pivot u * a) x := by
  rw [align,align,map_add,add_right_comm]
  simp only [rotation_apply,Circle.coe_mul,mul_assoc]

theorem align_trace (h : Gap d r) (u : ℝ) (hφ : φ ∈ Icc 0 π) :
    align d r u (tracePoint d r u (capRadius d r (π-φ))) = point r φ := by
  have hv : π-φ ∈ Icc 0 π := ⟨sub_nonneg.mpr hφ.2,sub_le_self _ hφ.1⟩
  rw [h.cap_point u hv,align,pivot,map_add,ArcLoop.turn,ArcLoop.turn,sub_add_cancel,
    show -(π/2)-u+(u+(π-φ)) = π/2-φ by ring]
  apply Complex.ext
  · rw [Complex.add_re,Complex.add_re,orbit_re,orbit_re,cos_neg,cos_pi_div_two,cos_pi_div_two_sub]
    simp only [point,Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,
      add_zero,zero_add]
  rw [Complex.add_im,Complex.add_im,orbit_im,orbit_im,sin_neg,sin_pi_div_two,sin_pi_div_two_sub]
  simp only [point,Complex.mul_im,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_one,zero_mul,add_zero]
  ring

theorem drift (hd : 0 < d) (hu : u ∈ Icc 0 (π/2)) (hl : 2*d*u ≤ L)
    (hv : v ∈ Icc 0 u) : Drift d L (d*sin v) (d*(1-cos v)) := by
  have hc : 0 ≤ cos v := cos_nonneg_of_mem_Icc
    ⟨by linarith only [hv.1,pi_pos],hv.2.trans hu.2⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi hv.1 (hv.2.trans (hu.2.trans (half_le_self pi_pos.le)))
  refine ⟨mul_nonneg hd.le hs,?_,mul_nonneg hd.le (sub_nonneg.mpr (cos_le_one _)),
    mul_le_of_le_one_right hd.le (sub_le_self _ hc),?_⟩
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((sin_le hv.1).trans hv.2) (by positivity)).trans hl
  linear_combination d^2 * sin_sq_add_cos_sq v

theorem align_dist (d r u v : ℝ) (z : ℂ) :
    ((align d r u z).re + d*sin v)^2 + ((align d r u z).im+r-d*(1-cos v))^2 =
      dist z (orbit d (u-v))^2 := by
  rw [← (rotation (pivot u)).dist_map,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,align,pivot,ArcLoop.turn,
    show -(π/2)-u+(u-v) = -(π/2)-v by ring,orbit_re,orbit_im,cos_sub,sin_sub,
    cos_neg,sin_neg,cos_pi_div_two,sin_pi_div_two]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem cover (h : Gap d r) (hN : 0 < N) (hr : N ≤ r)
    (hu : u ∈ Icc 0 (π/2)) (hl : 2*d*u ≤ L) (hz : z ∈ region d r 0 u) :
    align d r u z ∈ tube' r L ∪ W N L := by
  obtain ⟨θ,hθ,ht⟩ := ArcLoop.mem.mp hz
  have hv : u-θ ∈ Icc 0 u := ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  apply (drift h.large hu hl hv).cover h hN hr
  rw [align_dist,sub_sub_cancel]
  exact (sq_lt_sq₀ dist_nonneg h.pos.le).mpr ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn
end
