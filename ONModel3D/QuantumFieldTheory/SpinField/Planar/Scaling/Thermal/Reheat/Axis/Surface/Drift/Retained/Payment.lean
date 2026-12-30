module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Cost

/-! Bound the payment of the retained arm by the angular cutoff and the thermal charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α t p A : ℝ}

variable {ε v Q d : ℝ}

theorem charge_below (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hr : Rule (Surface.entropy τ) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (he : ε ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1)
    (h : Budget (Surface.entropy τ) α p t A) :
    smooth α (Equator.Loop.Probe.Straight.loss (Surface.entropy τ) (cutoff Q ε) v) t ≤
      2*(ε^(3/200:ℝ)/v)*A := by
  have hA := zero_le_one.trans h.one
  rcases le_total v (ε^(1/50:ℝ)) with hle|hle
  · have hh := Compare.hard (Surface.strip τ) ha hv.1 (hr.positive he) (Drift.Prefix.straight hI τ ha t)
    refine (hh.2.trans (h.arm _ hv)).trans ((small_arm he hv hle hA).trans ?_)
    have he' := he.1
    have hv' := hv.1
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) one_le_two
  exact (hr.split _ (root_mem he) _ hv hle _ hp _ _ h).trans (large_arm he hv hA)

theorem payment (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hr : Rule (Surface.entropy τ) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (he : ε ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    smooth α (Equator.Loop.Probe.Straight.loss (Surface.entropy τ) (cutoff Q ε) v) t +
        ε/cutoff Q ε * smooth α (arm (Surface.entropy τ) v) t ≤
      price Q * (ε^(3/200:ℝ)/v) * (1+charge (Surface.entropy τ) α p t) := by
  let A := (2+8*coefficient Q)*(1+charge (Surface.entropy τ) α p t)
  have h : Budget (Surface.entropy τ) α p t A := absorbed hI τ ha hr hp t
  have hA := zero_le_one.trans h.one
  have hs := smooth_nonneg ha (fun s => (Edge.arm_bounds (Surface.strip τ) hv.1 s).1) t
  have hu : smooth α (arm (Surface.entropy τ) v) t ≤ v⁻¹*A := by
    refine (h.arm v hv).trans (mul_le_mul_of_nonneg_right ?_ hA)
    exact (rpow_le_rpow_of_exponent_ge hv.1 hv.2
      (by norm_num : (-1:ℝ) ≤ -1/4)).trans_eq (rpow_neg_one _)
  have hh := charge_below hI τ ha hr hp he hv h
  have hm := mul_le_mul (Index.discard hr.large he) hu hs
    (mul_nonneg (coefficient_nonneg Q) (rpow_nonneg he.1.le _))
  refine (add_le_add hh hm).trans_eq ?_
  unfold price A
  change 2 * _ * _ + (coefficient Q * _) * _ = _
  simp only [div_eq_mul_inv]
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained
end
