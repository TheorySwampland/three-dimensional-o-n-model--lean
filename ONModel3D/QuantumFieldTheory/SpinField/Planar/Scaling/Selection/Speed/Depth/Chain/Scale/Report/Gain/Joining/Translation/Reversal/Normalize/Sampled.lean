module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer

/-! Use one common vacuum from a reference trial. Equality along any nontrivial punctured sample fixes the normalized numerator throughout the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {s : ℝ} {ℓ : Filter ℝ} [ℓ.NeBot]
    {D : ℂ → ℂ} {a : ℝ → ℂ} {G L : ℂ → Finset Site → ℂ}

def samplePrice (U : Finset Site) (L : ℂ → Finset Site → ℂ) (x : ℝ) :=
  (total U L x)⁻¹

omit [ℓ.NeBot] in
theorem samplePrice_eq (h : ∀ᶠ x : ℝ in ℓ, total U L x = 1 / a x) :
    ∀ᶠ x : ℝ in ℓ, samplePrice U L x = a x := by
  filter_upwards [h] with x hx
  rw [samplePrice,hx,one_div,inv_inv]

theorem sample_total (hℓ : ℓ ≤ 𝓝[≠] 0) (hs : 0 < s)
    (hd : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ D z)
    (h₀ : ∀ z ∈ ball (0:ℂ) s, Local z U L)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z U G)
    (he : ∀ᶠ x : ℝ in ℓ, total U G x = D x * total U L x) :
    Set.EqOn (total U G) (fun z => D z * total U L z) (ball (0:ℂ) s) := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) ℓ (𝓝[≠] 0) :=
    Acceleration.Order.real_tendsto.mono_left hℓ
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun z hz => total_regular (hg z hz))
    (fun z hz => (hd z hz).mul (total_regular (h₀ z hz)))
    (convex_ball (0:ℂ) s).isPreconnected (mem_ball_self hs) (ht.frequently he.frequently)

theorem Represents.of_sample_total (hℓ : ℓ ≤ 𝓝[≠] 0) (hs : 0 < s)
    (hd : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ D z)
    (h₀ : ∀ z ∈ ball (0:ℂ) s, Local z U L)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z U G)
    (he : ∀ᶠ x : ℝ in ℓ, total U G x = D x * total U L x) :
    Represents U s (samplePrice U L) D G := by
  refine ⟨hd,hg,?_⟩
  filter_upwards [Acceleration.Order.real_tendsto.eventually
    ((isOpen_ball.eventually_mem (mem_ball_self hs)).filter_mono nhdsWithin_le_nhds)] with x hx
  rw [samplePrice,div_inv_eq_mul]
  exact sample_total hℓ hs hd h₀ hg he hx

theorem Represents.of_sampled (hℓ : ℓ ≤ 𝓝[≠] 0) (hs : 0 < s)
    (hd : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ D z)
    (h₀ : ∀ z ∈ ball (0:ℂ) s, Local z U L)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z U G)
    (hf : ∀ᶠ x : ℝ in ℓ, total U L x = 1 / a x)
    (he : ∀ᶠ x : ℝ in ℓ, total U G x = D x / a x) :
    Represents U s (samplePrice U L) D G := by
  refine Represents.of_sample_total hℓ hs hd h₀ hg ?_
  filter_upwards [hf,he] with x hx hy
  rw [hy,hx,one_div,div_eq_mul_inv]

theorem Represents.of_cross (hℓ : ℓ ≤ 𝓝[≠] 0) (hs : 0 < s)
    (hd : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ D z)
    (h₀ : ∀ z ∈ ball (0:ℂ) s, Local z U L)
    (hg : ∀ z ∈ ball (0:ℂ) s, Local z U G)
    (he : ∀ᶠ x : ℝ in ℓ, ∃ c : ℂ, D x = c * total U G x ∧ 1 = c * total U L x) :
    Represents U s (samplePrice U L) D G := by
  refine Represents.of_sample_total hℓ hs hd h₀ hg ?_
  filter_upwards [he] with x hx
  obtain ⟨c,hc,hc'⟩ := hx
  rw [hc,mul_comm c,mul_assoc,← hc',mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
