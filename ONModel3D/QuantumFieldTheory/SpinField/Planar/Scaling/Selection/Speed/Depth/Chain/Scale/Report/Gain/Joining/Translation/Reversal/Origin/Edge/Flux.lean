module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cancel the fixed graph price after applying the radial and annular estimates. No unnormalized bound is required uniformly in the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow
open Acceleration.Support (Fiber)
open Acceleration.Start (Source drop includeCell drop_include)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

namespace Far

variable {κ V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Frame κ} {u r : ℝ} {θ a : Wide} {R X : Finset Site}
    (S : Source G u r θ V)
    (U : Site → A → Acceleration.Support.Space G (r/2) r {0})
    (p : ↥R → A) (ha : a.val < θ.val)


open MeasureTheory Network.Flow.Room
open Network.Volume (Space unitVolume unitVolume_pos)
open Acceleration.Start.Local (region)
variable {F : Frame κ} {T : Tuning κ} {c : ℝ}
    {B K : ℝ} {f : Flow.Family → Space → ℝ}

def flux (G : Frame κ) (a : Wide) (c r : ℝ) (f : Flow.Family → Space → ℝ)
    (w : Flow.Family) (n : ℕ) :=
  -(Acceleration.Start.Transfer.amount c w / Slot.price G a.val w) * ∫ z in (region r (box n))ᶜ, f w z

def exteriorPrice (G : Frame κ) (a : Wide) (c : ℝ) (w : Flow.Family) :=
  Slot.price G a.val w / Acceleration.Start.Transfer.amount c w

theorem exteriorPrice_pos (G : Frame κ) (a : Wide) (hc : 0 < c) (w : Flow.Family) :
    0 < exteriorPrice G a c w :=
  div_pos (Slot.price_pos _ _ _) (pow_pos hc _)

theorem flux_bound {n : ℕ} {L p : ℝ} {w : Flow.Family}
    (hr : 0 < r) (hn : 1 ≤ n) (hp : 0 < p) (hc : 0 < c)
    (hL : 0 < L) (hl : L ≤ r*n/2) (hu : r*n/2 ≤ L*p)
    (hi : IntegrableOn (f w) (outer L))
    (hs : ‖∫ z in outer L, f w z‖ ≤ B * exteriorPrice G a c w) (hK : 0 ≤ K)
    (hf : ∀ᵐ z ∂volume.restrict (outer L), ‖f w z‖ ≤ K * exteriorPrice G a c w * (‖z‖⁻¹)^3) :
    ‖flux G a c r f w n‖ ≤ B + K * ((8*p)^3 * unitVolume) := by
  have hd := exteriorPrice_pos G a hc w
  have he : Acceleration.Start.Transfer.amount c w / Slot.price G a.val w = (exteriorPrice G a c w)⁻¹ := by
    rw [exteriorPrice,inv_div]
  rw [flux,norm_mul,norm_neg,he,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
    inv_mul_le_iff₀ hd]
  refine (exterior_bound hr hn hp hL hl hu hi hs (mul_nonneg hK hd.le) hf).trans_eq ?_
  ring

theorem flux_limit {w : Flow.Family} (G : Frame κ) (a : Wide) (c : ℝ)
    (hr : 0 < r) {L : ℝ} (hi : IntegrableOn (f w) (outer L)) :
    Tendsto (flux G a c r f w) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (2 * L / r))
  have hn' : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hx := (div_le_iff₀ hr).mp ((le_max_right _ _).trans hn.le)
  have ht := exterior_limit r ⟨n,hi.mono_set (exterior hr hn' (by linarith only [hx]))⟩
  change Tendsto (fun n => flux G a c r f w n) atTop (𝓝 0)
  simpa only [flux,mul_zero] using! ht.const_mul (-(Acceleration.Start.Transfer.amount c w / Slot.price G a.val w))

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
