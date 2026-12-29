module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Port.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Slope.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the old corner the line becomes the horizontal axis. After the
rest of the new wall has been read, the enlarged box contains the full
upper buffer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Tip

variable {r d q t H W : ℝ} {z : ℂ}

def axis (t : ℝ) : ℂ := ‖Complex.mk (-1) t‖⁻¹ • Complex.mk (-1) t

def chart (t : ℝ) (z : ℂ) := z*axis t

theorem pos (t : ℝ) : 0 < ‖Complex.mk (-1) t‖ := by
  refine norm_pos_iff.mpr (fun h => ?_)
  have he := congrArg Complex.re h
  norm_num at he

theorem unit (t : ℝ) : ‖axis t‖ = 1 := by
  rw [axis,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos t).le),
    inv_mul_cancel₀ (pos t).ne']

theorem rigid (t : ℝ) : Front.Rigid (chart t) := by
  change Front.Rigid (fun z => z * axis t)
  simpa only [sub_zero] using Chart.rigid (unit t) 0

theorem norm (t : ℝ) (z : ℂ) : ‖chart t z‖ = ‖z‖ := by
  rw [chart,norm_mul,unit,mul_one]

theorem above (t : ℝ) (z : ℂ) : 0 < (chart t z).im ↔ z.im < t*z.re := by
  rw [chart,axis,mul_smul_comm,Complex.smul_im,smul_eq_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr (pos t))]
  simp only [Complex.mul_im]
  constructor <;> intro h <;> linarith only [h]

def point (r d q t H : ℝ) :=
  Move.extra r d t H \ Band.loose r d q t H

theorem window_point (r d q t H : ℝ) : Sweep.Window (point r d q t H) :=
  (Band.window_extra ..).sdiff (Band.window_loose ..)

theorem size (hz : z ∈ point r d q t H) : ‖z‖ < 2*q^2*r := by
  have hx : |z.re| < q^2*r := lt_of_not_ge fun he => hz.2 ⟨hz.1, Or.inl he⟩
  have hy : |z.im| < q^2*r := lt_of_not_ge fun he => hz.2 ⟨hz.1, Or.inr he⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith only [hx,hy])

theorem width (hr : 0 < r) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (hq : 0 < q) (hδ : 16*q/d ≤ d/256) :
    2*q^2*r ≤ d/8*r/8 := by
  have h := (div_le_iff₀ hd.1).mp hδ
  have he := mul_le_mul_of_nonneg_right hd.2 hd.1.le
  have hq' : q ≤ 1 := by linarith only [h,he,hd.2]
  have hp := mul_le_mul_of_nonneg_right hq' hq.le
  exact (mul_le_mul_of_nonneg_right
    (show 2*q^2 ≤ d/8/8 by linarith only [h,he,hp,hq]) hr.le).trans_eq (by ring)

theorem inside (hb : 2*q^2*r ≤ d/8*r/8) :
    point r d q t H ⊆ Chart.lip (chart t) (d/8*r) (2*q^2*r) := by
  intro z hz
  have h := size hz
  rw [← norm t z] at h
  exact ⟨(Complex.abs_re_le_norm _).trans_lt (h.trans_le hb),
    ((above t z).mpr hz.1.2.2.2).le,
    (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt h)⟩

theorem local_region (hr : 0 < r) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (hH : H ∈ Icc (r/3) r) (hW : W ∈ Icc r (5*r))
    (hz : ‖z‖ < 2*(d/8*r)) (h : z.im < t*z.re) :
    z ∈ wall W t H ∪ Move.extra r d t H := by
  have hh := mul_le_mul_of_nonneg_right hd.2 hr.le
  have hx := (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz))
  have hy := (abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hz)).1
  have hv : -H < z.im := by linarith only [hr,hh,hy,hH.1]
  rcases lt_or_ge 0 z.re with hp|hp
  · exact Or.inl ⟨hp,by linarith only [hr,hh,hx.2,hW.1],hv,h⟩
  exact Or.inr ⟨by linarith only [hr,hh,hx.1,mul_pos hd.1 hr],hp,hv,h⟩

end Tip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
