module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer

/-! Use cross multiplication when a distant vacuum can vanish. An analytic quotient from one small chart represents the physical reading wherever the latter is defined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter Metric
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {f g a b : ℂ → ℂ} {s C : ℝ} {t : ℂ}

theorem cross (hs : 0 < s) (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) s))
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) s))
    (ha : AnalyticOnNhd ℂ a (ball (0:ℂ) s))
    (hb : AnalyticOnNhd ℂ b (ball (0:ℂ) s))
    (he : ∀ᶠ x : ℝ in 𝓝[≠] 0, f x * b x = g x * a x) :
    ∀ z ∈ ball (0:ℂ) s, f z * b z = g z * a z :=
  fun _ hz => Translation.Reversal.Normalize.punctured
    (p := fun z => f z * b z) (q := fun z => g z * a z) hs
    (fun z h => (hf z h).mul (hb z h))
    (fun z h => (hg z h).mul (ha z h)) he hz

theorem ratio (hs : 0 < s) (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) s))
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) s))
    (ha : AnalyticOnNhd ℂ a (ball (0:ℂ) s))
    (hb : AnalyticOnNhd ℂ b (ball (0:ℂ) s))
    (he : ∀ᶠ x : ℝ in 𝓝[≠] 0, f x * b x = g x * a x)
    (ht : t ∈ ball (0:ℂ) s) (h₁ : a t ≠ 0) (h₂ : b t ≠ 0) :
    f t / a t = g t / b t :=
  (div_eq_div_iff h₁ h₂).mpr (cross hs hf hg ha hb he _ ht)

theorem continued (hs : 0 < s) (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) s))
    (ha : AnalyticOnNhd ℂ a (ball (0:ℂ) s))
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) s) ∧ ∀ z ∈ ball (0:ℂ) s, ‖g z‖ ≤ C)
    (he : ∀ᶠ x : ℝ in 𝓝[≠] 0, f x = g x * a x) :
    (∀ z ∈ ball (0:ℂ) s, f z = g z * a z) ∧
    ∀ z ∈ ball (0:ℂ) s, a z ≠ 0 → f z / a z = g z ∧ ‖f z / a z‖ ≤ C := by
  have hw : ∀ z ∈ ball (0:ℂ) s, f z = g z * a z :=
    fun _ hz => Translation.Reversal.Normalize.punctured
      (p := f) (q := fun z => g z * a z) hs hf
      (fun z h => (hg.1 z h).mul (ha z h)) he hz
  refine ⟨hw,fun z hz hn => ?_⟩
  rw [hw z hz,mul_div_cancel_right₀ _ hn]
  exact ⟨rfl,hg.2 z hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
