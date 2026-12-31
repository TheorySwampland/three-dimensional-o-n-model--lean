module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Endpoint
import Mathlib.Analysis.Analytic.Constructions


/-! A common meromorphic denominator gives a single element
representing every ordinary shell sum. No uniformity of the rate of
convergence, and no nonsingularity at one, are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


theorem continuation (hD : AnalyticOnNhd ℝ D (Set.Icc 0 1))
    (hY : AnalyticOnNhd ℝ Y (Set.Icc 0 1)) (L : E →L[ℝ] ℝ)
    (hs : ordinary f s) (he : ∀ᶠ t in 𝓝 (0:ℝ), L (Y t) = D t * series f t) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), L (Y t) = D t * series f t := by
  have hl : AnalyticOnNhd ℝ (fun t => L (Y t)) (Set.Ico 0 1) :=
    fun t ht => (L.analyticAt _).comp (hY t (Ico_subset_Icc_self ht))
  have hr : AnalyticOnNhd ℝ (fun t => D t * series f t) (Set.Ico 0 1) :=
    fun t ht => (hD t (Ico_subset_Icc_self ht)).mul (hs.analytic t ht)
  have h := hl.eqOn_of_preconnected_of_eventuallyEq hr isPreconnected_Ico
    (left_mem_Ico.mpr zero_lt_one) he
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht using h ht

theorem extract (hD : AnalyticOnNhd ℝ D (Set.Icc 0 1)) (h₀ : D 0 ≠ 0)
    (hY : AnalyticOnNhd ℝ Y (Set.Icc 0 1)) :
    ∃ v : E, ∀ (L : E →L[ℝ] ℝ) (f : ℕ → ℝ) (s : ℝ), ordinary f s →
      (∀ᶠ t in 𝓝 (0:ℝ), L (Y t) = D t * series f t) → L v = s := by
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hn : ¬∀ᶠ t in 𝓝 (1:ℝ), D t = 0 := by
    intro h
    exact h₀ (hD.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (fun _ _ => analyticAt_const) isPreconnected_Icc h₁ h (left_mem_Icc.mpr zero_le_one))
  obtain ⟨k,g,hg,hg₀,hg'⟩ := (hD _ h₁).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  obtain ⟨v,hv⟩ := peel k (hY _ h₁)
  refine ⟨(g 1)⁻¹ • v,fun L f s hs he => ?_⟩
  have ht := (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hs.limit
  rw [map_smul,smul_eq_mul,hv L _ _ ht,inv_mul_cancel_left₀ hg₀]
  filter_upwards [hg'.filter_mono nhdsWithin_le_nhds,continuation hD hY L hs he] with t ht hd
  rw [hd,ht,smul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
