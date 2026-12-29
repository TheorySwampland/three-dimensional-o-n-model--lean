module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Propagate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponentially accurate edge estimates give a common passage for both orders. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter Real Set

theorem passage_of_edges {ι : Type*} {V : Filter ι} {r : ι → ℝ} (hr : Tendsto r V atTop)
    {s u d H B : ℝ} (hd : 0 < d) (hds : d ≤ s) (hu : |u| + 3 * d ≤ H) (hB : 1 ≤ B)
    {F G J : ι → ℂ → ℂ} (hF : ∀ᶠ i in V, DifferentiableOn ℂ (F i) (box (-d) d H))
    (hslow : Slow V r F (box (-d) d H))
    (hG : ∀ᶠ i in V, DifferentiableOn ℂ (G i) (box 0 d H) ∧
      ∀ z ∈ box 0 d H, ‖G i z‖ ≤ B)
    (hJ : ∀ᶠ i in V, DifferentiableOn ℂ (J i) (box 0 d H) ∧
      ∀ z ∈ box 0 d H, ‖J i z‖ ≤ B)
    (h₁ : Fast V r (fun i z => F i z - G i z) (box d d H))
    (h₂ : Fast V r (fun i z => F i (-z) - J i z) (box d d H)) :
    Passage V s u G J := by
  obtain ⟨δ, hδ, he₁⟩ := h₁
  obtain ⟨γ, hγ, he₂⟩ := h₂
  let k : ℝ := min δ γ / (2 * d^2)
  have hd₂ : 0 < d^2 := by positivity
  have hk : 0 < k := div_pos (lt_min hδ hγ) (by positivity)
  have hkd : 2 * k * d^2 = min δ γ := by
    calc
      2 * k * d^2 = (min δ γ / (2 * d^2)) * (2 * d^2) := by unfold k; ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let A : ι → ℝ := fun i => k * r i
  have hA : Tendsto A V atTop := hr.const_mul_atTop hk
  have hscale : Tendsto (fun i => A i * d^2) V atTop := hA.atTop_mul_const hd₂
  have hheight : 2 * d ≤ H := by linarith only [hu, hd, abs_nonneg u]
  have hnegbox : MapsTo (fun z : ℂ => -z) (box (-d) d H) (box (-d) d H) := by
    intro z hz
    change -d ≤ (-z).re ∧ (-z).re ≤ d ∧ |(-z).im| ≤ H
    simp only [Complex.neg_re, Complex.neg_im, abs_neg]
    exact ⟨by linarith only [hz.2.1], by linarith only [hz.1], hz.2.2⟩
  have hneg : DifferentiableOn ℂ (fun z : ℂ => -z) (box (-d) d H) :=
    differentiable_id.neg.differentiableOn
  refine ⟨A, B, d, H, hA, hd, hds, hu, ?_⟩
  filter_upwards [hF, hG, hJ, he₁, he₂, hslow (k * d^2) (mul_pos hk hd₂),
    hA.eventually_gt_atTop 0, hscale.eventually_ge_atTop 1, hr.eventually_ge_atTop 0]
    with i hFi hGi hJi heGi heJi hFiBound hAi hAiScale hri
  have hgrowth (z : ℂ) (hz : z ∈ box (-d) d H) : ‖F i z‖ ≤ B * exp (A i * d^2) := by
    have ha : k * d^2 * r i = A i * d^2 := by unfold A; ring
    exact ((hFiBound z hz).trans_eq (congrArg exp ha)).trans
      (le_mul_of_one_le_left (exp_pos _).le hB)
  have hedge {c : ℝ} (hc : min δ γ ≤ c) : exp (-c * r i) ≤ B * exp (-(2 * A i * d^2)) := by
    have ha : 2 * A i * d^2 = min δ γ * r i := by
      unfold A
      rw [← hkd]
      ring
    have hh : -c * r i ≤ -(2 * A i * d^2) := by
      rw [ha, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hc hri)
    exact (exp_le_exp.mpr hh).trans (le_mul_of_one_le_left (exp_pos _).le hB)
  have hmatch {f g : ℂ → ℂ}
      (hf : DifferentiableOn ℂ f (box (-d) d H))
      (hb : ∀ z ∈ box (-d) d H, ‖f z‖ ≤ B * exp (A i * d^2))
      (hg : DifferentiableOn ℂ g (box 0 d H) ∧ ∀ z ∈ box 0 d H, ‖g z‖ ≤ B)
      (he : ∀ z ∈ box 0 d H, z.re = d → ‖f z - g z‖ ≤ B * exp (-(2 * A i * d^2))) :
      Match (A i) B d H f g :=
    ⟨hAi, zero_le_one.trans hB, hd, hheight, hAiScale, hf.continuousOn,
      hf.mono (core_subset _ _ _), hb, hg.1.continuousOn, hg.1.mono (core_subset _ _ _), hg.2, he⟩
  refine ⟨F i, hmatch hFi hgrowth hGi ?_,
    hmatch (hFi.comp hneg hnegbox) (fun z hz => hgrowth (-z) (hnegbox hz)) hJi ?_⟩
  · intro z hz he
    exact (heGi z ⟨he.ge, hz.2⟩).trans (hedge (min_le_left _ _))
  · intro z hz he
    exact (heJi z ⟨he.ge, hz.2⟩).trans (hedge (min_le_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
