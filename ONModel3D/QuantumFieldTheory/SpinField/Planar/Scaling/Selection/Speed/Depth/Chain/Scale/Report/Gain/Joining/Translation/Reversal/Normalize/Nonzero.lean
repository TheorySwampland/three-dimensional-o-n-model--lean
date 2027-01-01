module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer

/-! The zero-price trial needs only an analytic table. Cross multiplication gives nonvanishing of the physical partition from the paid ordinary one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {t : ℂ} {s : ℝ}
    {D : ℂ → ℂ} {a : ℝ → ℂ} {u : ℝ → Finset Site → ℂ}
    {G L : ℂ → Finset Site → ℂ}

theorem Represents.nonzero (hd : Represents U s a D G)
    (h₀ : Represents U s a (fun _ => 1) L) (hs : 0 < s)
    (ht : t ∈ ball (0:ℂ) s) (hG : total U G t ≠ 0) :
    D t ≠ 0 := by
  have he := hd.cross h₀ hs ht
  rw [one_mul] at he
  exact right_ne_zero_of_mul (he.symm.trans_ne hG)

theorem Represents.ordinary
    (hd : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ D z)
    (hu : ∀ᶠ x : ℝ in 𝓝 0, D x = evaluate (x:ℂ) (u x) U)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hn : ∀ᶠ x : ℝ in 𝓝 0, a x ≠ 0)
    (hG : ∀ z, G z ∅ = 1)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z U G)
    (hw : ∀ X ⊆ U, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      G x X = (x:ℂ)^X.card * (u x X / a x)) :
    Represents U s a D G := by
  refine .of_div hd hg (hu.filter_mono nhdsWithin_le_nhds) fun X hX => ?_
  apply Eventually.filter_mono nhdsWithin_le_nhds
  rcases eq_empty_or_nonempty X with rfl|h
  · filter_upwards [he,hn] with x hx hx'
    simp [hx,hG,div_self hx']
  exact hw X hX h

theorem Represents.free
    (hu : ∀ᶠ x : ℝ in 𝓝 0, evaluate (x:ℂ) (u x) U = 1)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hn : ∀ᶠ x : ℝ in 𝓝 0, a x ≠ 0)
    (hG : ∀ z, G z ∅ = 1)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z U G)
    (hw : ∀ X ⊆ U, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      G x X = (x:ℂ)^X.card * (u x X / a x)) :
    Represents U s a (fun _ => 1) G :=
  .ordinary (fun _ _ => analyticAt_const) (hu.mono fun _ hx => hx.symm) he hn hG hg hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
