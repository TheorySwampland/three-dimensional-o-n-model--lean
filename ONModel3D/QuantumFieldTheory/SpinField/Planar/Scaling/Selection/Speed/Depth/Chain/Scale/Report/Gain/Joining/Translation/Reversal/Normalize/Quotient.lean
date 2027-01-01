module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Common

/-! Use the divided real packets only after establishing a nonzero physical vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] (Z : Tilt A)

variable {s δ K : ℝ} {z : ℂ}
    {a : ℝ → ℂ} {p : Factor} {u v : ℝ → Finset Site → ℂ}
    {G L Q : ℂ → Finset Site → ℂ}

theorem common_of_div (hs : 0 < s)
    (hu : ∀ᶠ x : ℝ in 𝓝 0, evaluate (x:ℂ) (u x) Z.zone = 1)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (a x).im = 0)
    (hn : ∀ᶠ x : ℝ in 𝓝 0, a x ≠ 0)
    (hQ : ∀ z, Q z ∅ = 1)
    (hq : ∀ z ∈ ball (0:ℂ) s, Local z Z.zone Q)
    (hw : ∀ X ⊆ Z.zone, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      Q x X = (x:ℂ)^X.card * (u x X / a x)) :
    ∃ p : Factor, Common Z s a p := by
  refine common Z hs hu he hr hQ hq fun X hX h => ?_
  filter_upwards [hw X hX h,hn] with x hx hx'
  exact of_div (g := u x) (f := Q x) hx' hx.symm

variable {Z} {U : Finset Site}

theorem Match.of_div (hn : ∀ᶠ x : ℝ in 𝓝 0, a x ≠ 0)
    (hw : ∀ X ⊆ U, ∀ᶠ x : ℝ in 𝓝 0,
      (x:ℂ)^X.card * G x X = (x:ℂ)^X.card * (u x X / a x)) :
    Match U a u G := by
  intro X hX
  filter_upwards [hw X hX,hn] with x hx hx'
  rw [hx,mul_left_comm (a x),mul_div_cancel₀ _ hx']

theorem Common.not_zero (h : Common Z s a p) : ∀ᶠ x : ℝ in 𝓝 0, a x ≠ 0 :=
  h.axis.mono fun _ hx => left_ne_zero_of_mul (hx.trans_ne one_ne_zero)

theorem Common.bare (h : Common Z s a p)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hg : ∀ᶠ x : ℝ in 𝓝 0, G x ∅ = 1)
    (hw : ∀ X ⊆ Z.zone, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      (x:ℂ)^X.card * G x X = (x:ℂ)^X.card * (u x X / a x)) :
    Match Z.zone a u G := by
  refine Match.of_div h.not_zero fun X hX => ?_
  rcases eq_empty_or_nonempty X with rfl|hn
  · filter_upwards [he,hg,h.not_zero] with x hx hx' hn'
    rw [hx,hx',div_self hn']
  exact hw X hX hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
