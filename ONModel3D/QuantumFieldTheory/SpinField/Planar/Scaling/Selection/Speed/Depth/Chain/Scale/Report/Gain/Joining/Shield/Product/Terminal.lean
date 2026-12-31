module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Pairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate each graph estimate with its own complexity and its
own activated set. The change of the private floor for k additional
letters only changes the series radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law splice)
open Real (exp)

namespace Letter

variable {I A Ω E Y : Type} [Fintype I] [Fintype A] [DecidableEq I]
    [MeasurableSpace Ω] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {K : Ω → I → Law A}
    {q : Law (I → A)} {κ C a b D r : ℝ} {g : (I → A) → ℝ}

private theorem absorb (C κ : ℝ) (n k : ℕ) :
    coefficient (κ⁻¹*C) n k = (κ⁻¹)^k * coefficient C n k := by
  unfold coefficient
  rw [mul_assoc,mul_pow,mul_div_assoc]

theorem Base.terminal (h : Base ν K q κ) (hg : ∀ w, g w ∈ Set.Icc 0 1)
    (hp : 0 < q.mean g) (n l : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hc : exp (2*(κ⁻¹*C)*r) ≤ 3/2)
    (μ : ℕ → Measure Y) (T : ℕ → Y → E) (B : ℕ → Y → ℝ)
    (hi : ∀ k, Integrable (B k) (μ k)) (hn : ∀ k y, 0 ≤ B k y)
    (hw : ∀ k, (∫ y, B k y ∂μ k) ≤ D * (coefficient C n k * r^k))
    (he : ∀ k y, ∃ (J : Finset I) (w : I → A) (S : Ω → E) (u : ℝ),
      J.card ≤ l+k ∧
      T k y = (∫ z, (Law.array (K z)).mean (fun v => g (splice J w v)) • S z ∂ν) ∧
      ‖T k y‖ ≤ B k y * exp (-(a*u)) ∧ (∀ z, ‖S z‖ ≤ B k y * exp (b*u)))
    {x : E} (hs : HasSum (fun k => ∫ y, T k y ∂μ k) x) :
    ‖x‖ ≤ 8*((κ⁻¹)^l*D)*exp (2*(κ⁻¹*C)*r*n)*(q.mean g)^(a/(a+b)) := by
  have hk := h.positive
  have hn' := q.mean_nonneg fun w => (hg w).1
  refine terminal_price ha hb hp (q.mean_le fun w => (hg w).2) (by positivity)
    (by positivity) hr hc hs ?_
  intro M _ k
  let F := exp (-(a*M)) + exp (b*M)*q.mean g
  have hf : 0 ≤ F := by unfold F; positivity
  have ht (y : Y) : ‖T k y‖ ≤ F * ((κ⁻¹)^(l+k)*B k y) := by
    obtain ⟨J,w,S,u,hj,he,ht,hs⟩ := he k y
    exact h.atom hg J w hj S he ha hb (hn k y) ht hs M
  refine (norm_integral_le_of_norm_le (((hi k).const_mul ((κ⁻¹)^(l+k))).const_mul F)
    (.of_forall ht)).trans ?_
  rw [integral_const_mul,integral_const_mul,absorb,pow_add]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hw k) (by positivity)) hf) ?_
  unfold F
  exact le_of_eq (by ring)

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
