module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Journal.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite difference at the two physical polygon radii

The entire horizontal price is compared before a radius is varied.
This leaves a difference of two disk-subtracted quantities and an
integral of the free slope, both on the original time scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

open Window.Pulse
open Probe.Straight (arm)
open Potential.Radial (armDifference)
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {S : Finset Sweep.Site → ℝ} {M K m q v b : ℝ} {n : ℕ}

private theorem patch_price (hK : 0 ≤ K) (hv : 0 < v) (hm : 0 < m)
    (ht : (n:ℝ)*v*q^2 ≤ 4*b^3*m^2) :
    (n:ℝ)^2 * (π*(3*(v*q))^2 * (K/(m/4)^2)) ≤
      n*v*(576*π*K*b^3) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 9*π*K*n*v)]

theorem strip_subtract (hs : StripEntropy S M) (hv : 0 < v) (t : ℝ) :
    v * (arm S v t - Tube.reading S t) =
      Sweep.cost S (exp t) (v*exp t) - diskCost S (exp t) - v*exp t*stripCeiling S := by
  rw [mul_sub,arm,mul_div_cancel₀ _ hv.ne',Tube.arm_eq hs,Tube.reading,stripGap,
    mul_comm (exp t) v]
  ring

theorem horizontal (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hp : ∀ u > 0, u^2 * TwoSided.pressure S (Step.halfDisk u) 0 ≤ K)
    (hn : 2 ≤ n) (hb : turn n ≤ 1/4) (hv : 0 < v) (hv' : v ≤ (turn n)^8) (t : ℝ) :
    polygonCost S n (exp (t+advance n v)) (exp (t+retreat n)) -
      polygonCost S n (exp t) (exp (t+retreat n)) ≤
        n*v*(arm S v t - Tube.reading S t) + n*v*(576*π*K*(turn n)^3) := by
  obtain ⟨hr,hq,hl,hl',hm,ht⟩ := geometry hn hb hv hv' t
  have h := disk_increment hs he hn hr hq hl hl' (mul_pos hv (exp_pos t)) hK hp
  have hc := h.trans (add_le_add le_rfl (patch_price hK hv hl ht))
  rw [polygonCost,polygonCost,hm,mul_assoc (n:ℝ) v,strip_subtract hs hv]
  linarith only [hc]

theorem point (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hp : ∀ u > 0, u^2 * TwoSided.pressure S (Step.halfDisk u) 0 ≤ K)
    (hn : 2 ≤ n) (hb : turn n ≤ 1/4) (hv : 0 < v) (hv' : v ≤ (turn n)^8)
    (t s : ℝ) :
    J S n (t+s+advance n v) - J S n (t+s) +
        π * drift (fun r => freeSlope S (turn n) (t+r)) (retreat n) (advance n v) s ≤
      n*v*armDifference (arm S) (Tube.reading S) v t s + n*v*(576*π*K*(turn n)^3) := by
  have hc : retreat n < 0 :=
    log_neg (by linarith only [hb]) (sub_lt_self _ (turn_half hn).1)
  have hl := (step hn hb hv hv').1
  exact (path hs hf he hn hc hl t s).trans (horizontal hs he hK hp hn hb hv hv' (t+s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
