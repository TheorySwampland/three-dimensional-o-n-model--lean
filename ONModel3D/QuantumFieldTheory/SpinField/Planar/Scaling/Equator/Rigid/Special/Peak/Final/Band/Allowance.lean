module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Ready
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price of the spatial approximation is fixed before
choosing the exponent of the transported sensor. The amplitude
of the marked estimate enters only linearly. -/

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

theorem price_linear (B G E : ℝ) : price B G E = price B 1 E * G := by
  unfold price sensorCost
  ring

theorem price_moderate (hb : 1 ≤ B) :
    Moderate (fun E => price B 1 E) := by
  have hp := zero_le_one.trans hb
  unfold price sensorCost fieldCost rate Optics.variation Optics.amplitude Optics.cost
  repeat' first
    | exact Moderate.variable_price
    | apply Moderate.add
    | apply Moderate.mul
    | apply Moderate.pow
    | apply Moderate.constant; positivity

theorem allowance (hb : 1 ≤ B) {K : ℝ} (hk : 1 ≤ K) :
    ∃ J ≥ (1:ℝ), ∀ m ≥ (1:ℝ), ∀ G ∈ Icc (0:ℝ) (exp (K*m)),
      exp m ≤ exp (J*m) ∧ price B G (exp m) ≤ exp (J*m) := by
  obtain ⟨D,hd,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventual_price (price_moderate hb))).exists
  have he := hk.trans (le_add_of_nonneg_left (zero_le_one.trans hd))
  refine ⟨D+K,he,fun m hm G hg => ⟨exp_le_exp.mpr
    (le_mul_of_one_le_left (zero_le_one.trans hm) he),?_⟩⟩
  rw [price_linear,add_mul,exp_add]
  exact mul_le_mul (hh m hm) hg.2 hg.1 (exp_pos _).le

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
