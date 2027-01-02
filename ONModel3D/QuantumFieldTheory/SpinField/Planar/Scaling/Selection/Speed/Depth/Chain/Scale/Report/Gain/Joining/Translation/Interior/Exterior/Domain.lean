module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Dyadic

/-! Exponential tail estimate on the moving windows of the calibrated trial. The allowed integrand includes the physical cutoff of the bulk response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Filter MeasureTheory
open Network.Flow.Room (Enclosure octave_bounds)
open Network.Volume (Space)
open Acceleration.Start.Local (region region_measurable)
open Acceleration.Support (Fiber)
open Shield.Frontier.Letter.Activation.Record
open QFTInfra.Foundation (Point)
open scoped Classical Topology

variable {κ J : Type} [CommRing J] [Algebra ℝ J] {F G : Frame κ}
    {R X : Finset Site} {r c : ℝ} {m n : ℕ} {I : Flow.Family → Point 2 → J}
    {μ : Module.Dual ℝ J}

set_option maxHeartbeats 1100000

open Real (exp log)

variable {η a : Wide}

theorem Decays.dyadic (h : Decays F G η c I μ) (hc : 1 ≤ c)
    (hf : 2 ≤ F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.protect = F.protect) (hr : 0 < r) (hu : r/2 ≤ 1)
    (ha : η.val ≤ a.val) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 8*n ≤ N →
      ∀ R ⊆ Translation.window n, η.val * gapCost G R.card ≤ 1 → ∀ X : Finset Site, Translation.window N ⊆ X →
      ∀ w : Fiber G (r/2) r R, ∀ f : Space → ℝ, (∀ y, ‖f y‖ ≤ ‖μ (I w.val (WithLp.ofLp y))‖) →
        Acceleration.Start.Transfer.amount c w.val * ‖∫ y in (region r X)ᶜ, f y‖ ≤
          B * exp (-log 2 * N) * Slot.price G a.val w.val := by
  obtain ⟨L,B,_,hB,hI⟩ := h.tail hc hf hp hl he hr hu ha
  refine ⟨B,hB,?_⟩
  filter_upwards [window_threshold L] with N hN n hn R hR hcard X hX w f hf₀
  exact (hI _ _ (window_size n) (window_size N) (hN n hn) R hR hcard X hX w f hf₀).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (window_ratio hn) hB)
      (Slot.price_pos ..).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
