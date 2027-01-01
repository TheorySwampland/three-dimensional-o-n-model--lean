module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Gain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Positive directions accepted by the source estimate. The magnetic
coordinate is allowed a small power at the moving endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}


structure Accept (w : Window) (L : ℝ) (c x : Point 2) (d : State w) : Prop where
  wide : Wide L c x (input w d)
  positive : 0 ≤ input w d
  height : ∀ y, input w d y ≤ ((1+‖y-c‖)^4)⁻¹
  charge : ∀ y : Disc w, |d.2 y| ≤ depth y.val^(1/16:ℝ)

theorem pin_le (w : Window) (y : Point 2) : ‖(pin w y).val‖ ≤ ‖y‖ := by
  rcases le_total ‖y‖ (extent w) with h|h
  · rw [pin_mem h]
  exact (show ‖(pin w y).val‖ ≤ extent w by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (pin w y).property).trans h

theorem Accept.slope_bound (h : Accept w L c x d) (F : Frame) (z : Site) :
    |slope F w d z| ≤ depth (F.position z)^(1/16:ℝ) :=
  (h.charge _).trans (rpow_le_rpow (depth_pos _).le
    (add_le_add le_rfl (pin_le ..)) (by norm_num))

theorem Accept.bound (h : Accept w L c x d) (hj : Suitable F 1 c J) (e : Mode) :
    Endpoint.Bound F e (multiplier F w J d e) := by
  intro z
  have h₁ : |J z| ≤ 1 :=
    hj.elim (fun he => he.bound _) (fun he => (he z).trans (min_le_left ..))
  have h₂ : |if e.1 then slope F w d 0 else (1:ℝ)| ≤ 1 := by
    split
    · simpa only [Frame.position_zero,depth,norm_zero,add_zero,one_rpow] using h.slope_bound F 0
    exact abs_one.le
  rw [multiplier,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁)).trans ?_
  unfold Endpoint.factor
  split
  · exact h.slope_bound F z
  exact abs_one.le

structure Arcs (w : Window) (L : ℝ) (c x : Point 2) (b : State w)
    (R : State w → ℝ) (F : Frame) (K p C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ R
  nonneg : 0 ≤ C
  exponent : 0 < p
  mass : ∀ d, Accept w L c x d → Series K (partition F (input w b) (input w d))
  base : 0 < F.mass (input w b)
  control : ∀ d, Accept w L c x d →
    Controlled C p (fun t => inc R b d t * partition F (input w b) (input w d) t)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
