module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Upper.Drop
public import UniqueCFT.Entropy.Inner.Polygon.Subarc
public import UniqueCFT.Selection.PotentialFillet
import Mathlib.Tactic.Ring

/-! The full isolated arc, with the cosine correction retained,
bounds the motion by the negative free slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M q t D : ℝ}

open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder (filletWeight isolated deficit)

theorem deficit_upper_arc (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hn : 2 ≤ n) (q t : ℝ) :
    2 * n * (exp t)^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * drop S n q t θ) ≤
      n * deficit S (exp t) (turn n) := by
  have ha : turn n ∈ Ioo 0 π :=
    ⟨(turn_half hn).1, (turn_half hn).2.trans_lt (half_lt_self pi_pos)⟩
  have hi := integrable_radialWeight n (integrable_drop hs n q t (turn n))
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.le).mp
    (Shoulder.fillet_integrable hs.site (exp t) (turn n) 0 (turn n))
  have hb : (∫ θ in Ioo 0 (turn n), radialWeight n θ * drop S n q t θ) ≤
      ∫ θ in Ioo 0 (turn n), filletWeight (turn n) θ * isolated S (exp t) (turn n) θ := by
    refine integral_mono_ae hi (hj.mono_set Ioo_subset_Ioc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have ht := Ioo_subset_Icc_self hθ
    have hd : drop S n q t θ ≤ isolated S (exp t) (turn n) θ :=
      subarc_bound hs hf he (exp_pos _) ha ht le_rfl (by rw [sub_self,add_zero]) _
    rw [show filletWeight (turn n) θ = radialWeight n θ by unfold radialWeight filletWeight; ring]
    exact mul_le_mul_of_nonneg_left hd (radialWeight_nonneg hn ht)
  rw [deficit, integral_Ioc_eq_integral_Ioo, ← mul_assoc,
    show (n:ℝ)*(2*(exp t)^2) = 2 * n * (exp t)^2 by ring]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem flow_reverse (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hn : 2 ≤ n) (q t : ℝ) :
    flow S n q t ≤ -π * freeSlope S (turn n) t := by
  have heq : π / turn n = n :=
    (div_eq_iff (turn_half hn).1.ne').mpr (turn_mul (by omega : 0 < n)).symm
  refine (sub_le_sub (deficit_upper_arc hs hf he hn q t)
    (le_refl (sideFactor n * (straightLog S t - pairLog S t)))).trans_eq ?_
  rw [freeSlope,tangentFactor,sideFactor]
  have hh (a : ℝ) : π * (a/turn n) = (n:ℝ) * a := by
    rw [← mul_div_assoc,mul_comm π a,mul_div_assoc,heq,mul_comm]
  rw [neg_mul,mul_sub π,← mul_assoc π,hh,hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
