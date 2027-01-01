module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Weight

/-! Identity of the physical germs determines the marked Taylor coefficients on the common analytic disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric
open Shield.Frontier.Letter.Activation.Record (priceWord)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A]
    {X Y U : Finset Site} {T T' : Tilt A}
    {δ K s C ε : ℝ} {ξ : ℂ} {k i : ℕ}
open Shield.Frontier.Letter.Activation.Record (priceWord_analytic priceWord_bound)
variable [Fintype A]
    {L : ∀ Y : Finset Site, (↥Y → A) → ℂ → ℂ}

variable {f : ℂ → ℂ}

theorem recognize (hd : T.Disk δ K) (hs : 0 < s) (hs' : s ≤ δ)
    (hL : ∀ Y ⊆ X, ∀ w, AnalyticOnNhd ℂ (L Y w) (ball 0 s))
    (hf : AnalyticOnNhd ℂ f (ball 0 s))
    (he : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t = evaluate T U X L t) :
    f =ᶠ[𝓝 0] evaluate T U X L := by
  have h : AnalyticOnNhd ℂ (evaluate T U X L) (ball 0 s) :=
    fun z hz => analytic hd (ball_subset_ball hs' hz) (fun Y hY w => hL Y hY w z hz)
  filter_upwards [ball_mem_nhds (0:ℂ) hs] with z hz
  exact Normalize.punctured hs hf h he hz

theorem lower_vanish [Nonempty A] (hd : T.Disk δ K) (hs : 0 < s) (hs' : s ≤ δ)
    (hc : 0 ≤ C) (hL : ∀ Y ⊆ X, ∀ w, AnalyticOnNhd ℂ (L Y w) (ball 0 s) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖L Y w z‖ ≤ C)
    (hf : AnalyticOnNhd ℂ f (ball 0 s))
    (he : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t = evaluate T U X L t)
    (hi : i < X.card) : coeff f i = 0 := by
  rw [coeff_eq (recognize hd hs hs' (fun Y hY w => (hL Y hY w).1) hf he)]
  exact order hd hs hs' hc hL hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
