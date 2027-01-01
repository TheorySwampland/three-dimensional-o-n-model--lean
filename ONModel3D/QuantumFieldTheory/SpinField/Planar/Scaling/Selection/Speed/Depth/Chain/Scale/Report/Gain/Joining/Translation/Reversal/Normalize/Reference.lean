module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Scale

/-! The unstripped zero-price table recovers the reciprocal vacuum on the real germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {t α : ℂ} {s : ℝ}
    {g f : Finset Site → ℂ} {Q G : ℂ → Finset Site → ℂ}
    {u : ℝ → Finset Site → ℂ} {a : ℝ → ℂ}

def total (U : Finset Site) (Q : ℂ → Finset Site → ℂ) (z : ℂ) :=
  ∑ X ∈ U.powerset, Q z X

theorem total_regular (h : Local t U Q) : AnalyticAt ℂ (total U Q) t :=
  analyticAt_fun_sum _ fun X hX => h X (mem_powerset.mp hX)

theorem reciprocal (hu : ∀ᶠ x : ℝ in 𝓝 0, evaluate (x:ℂ) (u x) U = 1)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hQ : ∀ z, Q z ∅ = 1)
    (hw : ∀ X ⊆ U, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      (x:ℂ)^X.card * u x X = a x * Q x X) :
    ∀ᶠ x : ℝ in 𝓝 0, a x * total U Q x = 1 := by
  have hh : ∀ᶠ x : ℝ in 𝓝 0, ∀ X ∈ U.powerset,
      (x:ℂ)^X.card * u x X = a x * Q x X := by
    refine (eventually_all_finset _).mpr fun X hX => ?_
    rcases eq_empty_or_nonempty X with rfl|hn
    · filter_upwards [he] with x hx
      simp [hx,hQ]
    exact hw X (mem_powerset.mp hX) hn
  filter_upwards [hu,hh] with x hx hhx
  exact (weighted (f := Q x) (fun X hX => hhx X (mem_powerset.mpr hX))).symm.trans hx

theorem on_axis (h : ∀ᶠ x : ℝ in 𝓝 0, a x * total U Q x = 1)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (a x).im = 0) : RealNear (total U Q) := by
  filter_upwards [h,hr] with x hx hx'
  have hn : a x ≠ 0 := left_ne_zero_of_mul (hx.trans_ne one_ne_zero)
  have he : total U Q x = (a x)⁻¹ := mul_left_cancel₀ hn (hx.trans (mul_inv_cancel₀ hn).symm)
  simp [he,Complex.inv_im,hx']

theorem factor (hs : 0 < s)
    (hu : ∀ᶠ x : ℝ in 𝓝 0, evaluate (x:ℂ) (u x) U = 1)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (a x).im = 0)
    (hQ : ∀ z, Q z ∅ = 1)
    (hq : ∀ z ∈ ball (0:ℂ) s, Local z U Q)
    (hw : ∀ X ⊆ U, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0,
      (x:ℂ)^X.card * u x X = a x * Q x X) :
    ∃ p : Factor, p.val = total U Q ∧ ∀ᶠ x : ℝ in 𝓝 0, a x * p.val x = 1 := by
  have hh := reciprocal hu he hQ hw
  have h₀ := hh.self_of_nhds
  rw [vacuum hu he,one_mul,Complex.ofReal_zero] at h₀
  exact ⟨⟨_,h₀,total_regular (hq _ (mem_ball_self hs)),on_axis hh hr⟩,rfl,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
