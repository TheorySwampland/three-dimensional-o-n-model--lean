module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Leg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the logarithmic coefficient and the source
independently of the microscopic leg. -/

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

def weight (F : Frame) (p : Chart) (y z : Point 2) :=
  -Equator.Quiet.Profile.codim F.ν
    (F.t+Single.length (p.clock y) p.s (p.position y) z)

def value (F : Frame) (w : Window) (p : Chart) (y z : Point 2) :=
  Single.field F w (p.clock y) p.s (p.position y) z

theorem displacement (h : p.Price E) (hy : p.domain y) (hz : p.domain z) :
    |p.clock y - p.clock z| + ‖p.position y - p.position z‖ ≤ 2*E*‖y-z‖ := by
  rw [mul_assoc,two_mul,← Real.norm_eq_abs]
  exact add_le_add (h.clock.slope _ hy _ hz) (h.center.slope _ hy _ hz)

def rate (B E : ℝ) := B*(2*E)*(2*E)

theorem weight_pair (h : p.Price E) (hb : Optics.Constants F.ν B)
    (hy : p.domain y) (hz : p.domain z) (hd : ‖y-z‖ ≤ 1) :
    Pair (rate B E) (√‖y-z‖) (weight F p y z) (weight F p z z) := by
  have hi := zero_lt_one.trans_le hb.price.1
  have hp := zero_lt_one.trans_le h.one
  have h₁ : 1 ≤ 2*E := one_le_mul_of_one_le_of_one_le one_le_two h.one
  have hr : B ≤ rate B E := (le_mul_of_one_le_right hi.le h₁).trans
    (le_mul_of_one_le_right (by positivity) h₁)
  apply Pair.lipschitz _ _ _ hd
  · exact (abs_neg _).le.trans ((hb.slope _).trans hr)
  · exact (abs_neg _).le.trans ((hb.slope _).trans hr)
  unfold weight
  rw [neg_sub_neg,abs_sub_comm]
  refine (hb.change ..).trans ?_
  rw [add_sub_add_left_eq_sub]
  exact (mul_le_mul_of_nonneg_left (((h.at_point hy).length_change _ _ z).trans
    (mul_le_mul_of_nonneg_left (displacement h hy hz) (by positivity))) hi.le).trans_eq
      (by unfold rate; ring)

def fieldCost (B E : ℝ) := Optics.variation B E * (2*E)

theorem field_pair (h : p.Price E) (hb : Optics.Constants F.ν B) (hw : 1 ≤ w.f)
    (hy : p.domain y) (hz : p.domain z) (hd : ‖y-z‖ ≤ 1) :
    Pair (fieldCost B E) (√‖y-z‖) (value F w p y z) (value F w p z z) := by
  have hv := Optics.price_pos hb.price.1 h.one
  have hi := le_mul_of_one_le_right hv.le (one_le_mul_of_one_le_of_one_le one_le_two h.one)
  refine Pair.lipschitz (((h.at_point hy).value hb w _ _).trans hi)
    (((h.at_point hz).value hb w _ _).trans hi) ?_ hd
  have hk := (h.at_point hy).price_change (h.at_point hz) hb hw z
  exact hk.trans ((mul_le_mul
    (mul_le_of_le_one_right hv.le ((Source.Lattice.chartDecay_le _).trans (Source.Decay.unit _)))
    (displacement h hy hz) (add_nonneg (abs_nonneg _) (norm_nonneg _)) hv.le).trans_eq
      (by unfold fieldCost; ring))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
