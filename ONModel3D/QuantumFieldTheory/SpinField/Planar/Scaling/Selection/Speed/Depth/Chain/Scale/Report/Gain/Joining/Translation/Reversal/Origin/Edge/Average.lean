module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Flux
import Mathlib.Tactic.Positivity

/-! Integrate the exterior discrepancy against the prescribed word after one common radial choice, allowing the enclosing radius to grow with the observation box. -/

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


theorem flux_average {q : ∀ n, Table.Map (Fiber G u r (box n))}
    (hf : 0 < F.protect) (he : G.protect = F.protect) (hp : G.period = F.period)
    (hl : G.long = F.long) (hc : 0 < c) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h₀ : ∀ Q : Sphere, Q.1 = 0 → ∀ w : Fiber G (r/2) r R,
      Enclosure F w.val Q →
      IntegrableOn (f w.val) (outer (cutoff F T Q)) ∧
      ‖∫ z in outer (cutoff F T Q), f w.val z‖ ≤ B * exteriorPrice G a c w.val ∧
      ∀ᵐ z ∂volume.restrict (outer (cutoff F T Q)),
        ‖f w.val z‖ ≤ K * exteriorPrice G a c w.val * (‖z‖⁻¹)^3)
    (hq : ∀ᶠ n in atTop, ∀ h : R ⊆ box n, ∀ w, q n (place S h w) = flux G a c r f w.val n) :
    Tendsto (fun n => N.eval _ (letters S U p ha) (narrow S R (q n))) atTop (𝓝 0) := by
  have hq' := circles F G T hf he hp hl S.pos R
  have hd : 0 ≤ B + K * ((8*F.period)^3 * unitVolume) := by
    have := F.period_pos
    have := unitVolume_pos
    positivity
  refine letters_limit S U p ha hd ?_ ?_
  · filter_upwards [hq,hq',eventually_ge_atTop 1] with n hn hn' hn₀ h w
    obtain ⟨Q,hQ,hL,hU,hw⟩ := hn'
    obtain ⟨hi,hs,hm⟩ := h₀ Q hQ w (hw w)
    rw [hn h w]
    exact flux_bound S.pos hn₀ F.period_pos hc (cutoff_pos F T Q) hL hU hi hs hK hm
  intro w
  obtain ⟨_,Q,hQ,_,_,hw⟩ := hq'.exists
  refine (flux_limit (w := w.val) (f := f) G a c S.pos (h₀ Q hQ w (hw w)).1).congr' ?_
  filter_upwards [hq,StatisticalMechanics.eventually_subset_box R] with n hn h
  exact ((narrow_apply S (q n) h w).trans (hn h w)).symm

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
