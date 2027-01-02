module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Certified
import Mathlib.Tactic.Ring

/-! Read the real frozen initial value directly from the restored proxy on the same punctured samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed

open Reference Finset Filter Metric
open Acceleration.Register
open Translation.Packet (packets mem_packets grid seedRegister remaining outside)
open Translation.Attach (starts)
open Shield.Final.Fair (SlotIndex degree append payment)
open Shield.Final.Direct (Prefix Route)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {Z : Tilt A}
    {m N : ℕ} {H s : ℝ} {hH : 0 ≤ H}
    {U : ℕ → Finset Site} {X M W : Finset Site} {T : Finset (Finset Site)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {J : Finset Site → Finset SlotIndex → ℂ → ℂ}
    {y : Finset Site → ℝ → Finset SlotIndex → ℂ} {l : Filter ℝ}

open Shield.Final.Fair (Matches)

theorem sampled (hu : U 1 = Z.zone) (hl : l ≤ 𝓝[≠] 0)
    (he : ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, ∀ V,
      Prefix m H U N (M ∪ W) V → ∀ᶠ t : ℝ in l, J W V t = y W t V)
    (hw : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone) :
    ∀ᶠ t : ℝ in l, Matches H U t (y W t) 0 (M ∪ W) ∅
      (inserted (unpriced (sheet m Z hH M J) t) W) := by
  have hh : ∀ᶠ t : ℝ in l, ∀ T ∈ packets H (outside H Z.zone (M ∪ W)),
      sheet m Z hH M J t (W ∪ Acceleration.Register.support T) = (t:ℂ)^W.card * y W t (append ∅ 0 T) :=
    (eventually_all_finset _).mpr fun _ ht => real_value hu he hw ht
  filter_upwards [hh,hl self_mem_nhdsWithin] with t h ht
  intro T hT
  change T ∈ packets H (outside H (U 1) (M ∪ W)) at hT
  rw [hu] at hT
  have hn := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from ht)
  have hcard := (History.seed hw (T := T) (by rw [Shield.Final.first]; exact hT)).2
  rw [inserted,unpriced,degree,sum_empty,pow_zero,one_mul,h T hT,hcard,pow_add,
    ← mul_div_assoc,eq_div_iff (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
