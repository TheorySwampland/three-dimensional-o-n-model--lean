module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bulk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Keep only the sites in a physical annulus and pay their volume independently of the outer gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

namespace Trim

variable {R E h D' : ℝ} {u₁ u₂ : ℝ → ℝ}

open Equator.Quiet.Profile.Insertion (cut cut_mem cut_one cut_zero)

def useAt (F : Frame) (w : Window) (i : Fin 3) (d R : ℝ) (z : Site) :=
  coefficient F w.a w.L i z ≠ 0 ∧ ‖F.position z‖ ∈ Ioc d R

open scoped Classical
def belt (F : Frame) (w : Window) (i : Fin 3) (d R : ℝ) :=
  (box (F.extent w.L)).filter (useAt F w i d R)

variable {z : Site} {d : ℝ}

theorem space (h : useAt F w i d R z) (ha : 0 < w.a) (hl : 0 < w.L) :
    w.a < ‖F.position z‖ ∧ ‖F.position z‖ < 4*w.L := by
  constructor
  · by_contra! hn
    exact h.1 (by simp only [Source.Insertion.coefficient,cut_one ha hn,sub_self,mul_zero,zero_mul])
  by_contra! hn
  exact h.1 (by simp only [Source.Insertion.coefficient,cut_zero hl hn,mul_zero,zero_mul])

theorem volume (hr : 1 ≤ R * exp F.t) (w : Window) (i : Fin 3) (d : ℝ) :
    ((belt F w i d R).card:ℝ) * (exp F.t ^ 3)⁻¹ ≤ 27 * 9^3 * R^3 := by
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card ?_)) (by positivity)) (Frame.extent_volume hr)
  intro z hz
  have hm : ‖F.position z‖ ≤ R := (Finset.mem_filter.mp hz).2.2.2
  rw [Frame.position_norm,div_le_iff₀ (exp_pos _)] at hm
  rw [mem_box_norm,Frame.extent]
  exact hm.trans ((by linarith only [hr] : R*exp F.t ≤ 8*(R*exp F.t)).trans (Nat.le_ceil _))

theorem weight_le (h : useAt F w i d R z) (hj : |J z| ≤ 1) :
    |J z * coefficient F w.a w.L i z| ≤ (exp F.t ^ 3)⁻¹ * R := by
  have hv := cut_mem w.L (F.position z)
  have hu := cut_mem w.a (F.position z)
  have hi : |F.position z i| ≤ ‖F.position z‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) i
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hj).trans ?_
  have hm := inv_nonneg.mpr (pow_nonneg (exp_pos F.t).le 3)
  rw [Source.Insertion.coefficient,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg hm hv.1)
    (sub_nonneg.mpr hu.2))]
  refine mul_le_mul ?_ (hi.trans h.2.2) (abs_nonneg _) hm
  exact (mul_le_of_le_one_right (mul_nonneg hm hv.1) (sub_le_self _ hu.1)).trans
    (mul_le_of_le_one_right hm hv.2)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
