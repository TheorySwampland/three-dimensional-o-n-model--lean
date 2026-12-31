module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A new point belongs to a narrow band about the original
circle. The vertical cutoff keeps its meridian coordinate away
from both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

structure Band (θ r d : ℝ) (y : Space) : Prop where
  angle : θ ∈ belt
  radius : r ∈ widths
  unit : ‖y‖ = 1
  high : cos r - d < altitude θ 0 y
  low : altitude θ 0 y ≤ cos r
  time : d ∈ Ioc 0 (1/100)

variable {θ r h d q : ℝ} {y : Space} {z : ℂ}

theorem band_of_added (ht : θ ∈ belt) (hr : r ∈ widths) (hd : d ∈ Ioc 0 (1/100))
    (hh : 0 ≤ h) (hz : z ∈ tube (θ,r) (-d) h) (hn : z ∉ tube (θ,r) 0 h) :
    Band θ r d (stereo z) := by
  rw [mem_tube_altitude ht hr] at hz hn
  obtain ⟨s,hs,he⟩ := hz
  have h₀ : s < 0 := lt_of_not_ge fun h' => hn ⟨s,⟨h',hs.2⟩,he⟩
  refine ⟨ht,hr,stereo_unit _,?_,le_of_not_gt (fun h' => hn ⟨0,⟨le_rfl,hh⟩,h'⟩),hd⟩
  have hi := (abs_le.mp (height_error (stereo_unit z) θ s)).2
  rw [abs_of_neg h₀] at hi
  linarith only [he,hs.1,hi]

namespace Band

variable (b : Band θ r d y)
include b

theorem bounds : 0 < altitude θ 0 y ∧ altitude θ 0 y ≤ 1 :=
  ⟨by linarith only [b.high,(radius_bounds b.radius).2.2,b.time.2],b.low.trans (cos_le_one _)⟩

theorem altitude_error : 0 ≤ cos r ^ 2 - altitude θ 0 y ^ 2 ∧
    cos r ^ 2 - altitude θ 0 y ^ 2 ≤ 2*d := by
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ b.bounds.1.le b.low 2),?_⟩
  rw [sq_sub_sq,mul_comm]
  exact (mul_le_mul (show cos r - altitude θ 0 y ≤ d by linarith only [b.high])
    (show cos r + altitude θ 0 y ≤ 2 by linarith only [cos_le_one r,b.bounds.2])
    (add_nonneg (b.bounds.1.le.trans b.low) b.bounds.1.le) b.time.1.le).trans_eq (mul_comm _ _)

theorem meridian_bound : |meridianNormal θ y| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
  linarith only [meridian_unit b.unit θ,sq_nonneg (altitude θ 0 y),sq_nonneg (y 2)]

theorem interior (hq : q ∈ Ioc 0 (1/100)) (hd : 10^8*d ≤ q^2) (hy : 2*q < -y 2) :
    |meridianNormal θ y| < sin r - q^2 := by
  have hc : 0 < sin r - q^2 := by
    linarith only [(radius_bounds b.radius).1,pow_le_pow_left₀ hq.1.le hq.2 2]
  have hi := pow_lt_pow_left₀ hy (by linarith only [hq.1]) (by decide : 2 ≠ 0)
  rw [neg_sq] at hi
  rw [← sq_lt_sq₀ (abs_nonneg _) hc.le,sq_abs]
  linarith only [meridian_unit b.unit θ,sin_sq_add_cos_sq r,hi,b.altitude_error.2,hd,
    mul_le_of_le_one_left (sq_nonneg q) (sin_le_one r),sq_nonneg (q^2),sq_nonneg q]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
