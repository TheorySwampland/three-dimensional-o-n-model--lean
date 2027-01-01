module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the one-hole estimate at the two different centers,
holding the magnetic leg fixed in the absolute chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window}
    {m E A G B H : ℝ} {p : Chart} {y z : Point 2}

def SingleControl (F : Frame) (w : Window) (s m G : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) (1+3*m),
    Single.Bound F w t s (exp m) G ∧
    ∀ t' ∈ Icc (0:ℝ) (1+3*m), Single.Time F w t t' s (exp m) G

def sensorCost (G E : ℝ) := 2*E*(G*(E^3+E^2))

def leg (p : Chart) (F : Frame) (w : Window) (y z : Point 2) :=
  Single.point F w (p.clock y) p.s (p.position y) z

theorem sqrt_change {a : ℝ} (he : 1 ≤ E) (ha : a ≤ E*‖y-z‖) :
    a^(1/2:ℝ) ≤ E*√‖y-z‖ := by
  rw [← sqrt_eq_rpow]
  refine (sqrt_le_sqrt ha).trans ?_
  rw [sqrt_mul (zero_le_one.trans he)]
  exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨zero_le_one.trans he,by
    rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans he) he⟩) (sqrt_nonneg _)

theorem leg_pair (h : p.Price (exp m)) (hG : 0 ≤ G)
    (hg : SingleControl F w p.s m G) (hu : 0 < w.u)
    (hy : p.domain y) (hz : p.domain z) (hd : 1 ≤ exp m*‖z‖) :
    Pair (sensorCost G (exp m)) (√‖y-z‖) (leg p F w y z) (leg p F w z z) := by
  obtain ⟨hn,hs⟩ := Chart.Price.mark hd hu
  have hv : ‖z‖ ≤ 2*exp m := by
    unfold Chart.domain at hz
    linarith only [hz,h.room,exp_pos m]
  have he := h.one
  have hp := exp_pos m
  have hi (x) (hx : p.domain x) := h.center.value x hx
  obtain ⟨h₁,h₂⟩ := hg _ (h.duration' hy)
  have h₃ := (hg _ (h.duration' hz)).1
  have hb (a : ℝ) (ha : |a| ≤ G*Single.shape w.u z) :
      |a| ≤ sensorCost G (exp m) :=
    (ha.trans (mul_le_mul_of_nonneg_left hs hG)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [he]))
  refine ⟨hb _ (h₁.sensor _ (hi y hy) _ hn hv),hb _ (h₃.sensor _ (hi z hz) _ hn hv),?_⟩
  have h₄ := h₁.sensor_change _ (hi y hy) _ (hi z hz) _ hn hv
  have h₅ := (h₂ _ (h.duration' hz)).sensor _ (hi z hz) _ hn hv
  have hk := h.clock.slope _ hy _ hz
  rw [Real.norm_eq_abs] at hk
  have h₆ := sqrt_change he (h.center.slope _ hy _ hz)
  have h₇ := sqrt_change he hk
  have ho := mul_le_mul_of_nonneg_left hs hG
  have hi' := (h₄.trans (mul_le_mul ho h₆ (rpow_nonneg (norm_nonneg _) _)
    (by positivity)))
  have hj := (h₅.trans (mul_le_mul ho h₇ (rpow_nonneg (abs_nonneg _) _)
    (by positivity)))
  exact (abs_sub_le _ _ _).trans ((add_le_add hi' hj).trans_eq (by unfold sensorCost; ring))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
