module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Price

/-! A visit integrated over the past. The price estimate is needed only
on the event of the current decision, which is known from that past. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory LeeYang PhaseDiagram Moderate
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Record (Levels)
open Moderate.Sweep (Table outer first second Smooth linear cube_outer continuous_outer
  integral_level_bound)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b)
  (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (hca : c ≠ a) (hcb : c ≠ b) {R : (Vertex T → Spin N) → Finset (Vertex T)}

variable {A : Set (Table (Vertex T) (Residual a b))}
  (hv : ∀ σ, outer a b σ ∈ A → .inr x ∉ R σ) (hR : Adapted a b R)
  (hl : Levels R) (hm : MeasurableSet A)
  (hA : ∀ σ τ : Vertex T → Spin N, (∀ i ∈ R σ, spinProj a b (σ i) = spinProj a b (τ i)) →
    (outer a b τ ∈ A ↔ outer a b σ ∈ A))
  {w w' w'' : Table (Vertex T) (Residual a b) → ℝ}
  (h1 : Smooth (.inr x, ⟨c, hca, hcb⟩) w w') (h2 : Smooth (.inr x, ⟨c, hca, hcb⟩) w' w'')
  (hw : ∀ σ : Vertex T → Spin N, outer a b σ ∈ A → ∀ z' : Table (Vertex T) (Residual a b),
    (∀ i ∈ R σ, ∀ k, outer a b σ (i, k) = z' (i, k)) →
      outer a b σ (.inr x, ⟨c, hca, hcb⟩) = z' (.inr x, ⟨c, hca, hcb⟩) →
        w (outer a b σ) = w z' ∧ w' (outer a b σ) = w' z')
  {η : ℝ} (hη : 0 < η)

include hβ hs hs1 hh hh1 hv hR hl hm hA h1 h2 hw hη in
/-- The linear term of a visit against its price, in the mean over all configurations. -/
theorem mean_visit :
    |mean (pendantAction β p a b s h)
        ((outer a b ⁻¹' A).indicator (linear β p s h x hab ⟨hca, hcb⟩ R w))| ≤
      mean (pendantAction β p a b s h)
        ((outer a b ⁻¹' A).indicator (price β p s h x hab R η w')) := by
  let H := pendantAction (N := N) β p a b s h
  have hH : Continuous H := Moderate.Site.continuous_pendant β p s h
  have hs' (k : Fin N) : Continuous fun τ : Vertex T → Spin N => (τ (.inr x)).val k :=
    (Moderate.Site.continuous_spin k).comp (continuous_apply (Sum.inr x))
  have ho := (continuous_outer (I := Vertex T) a b).measurable
  have hB : MeasurableSet (outer a b ⁻¹' A) := ho hm
  have m1 : Measurable fun σ => first β p s h x hab (R σ) σ :=
    Record.measurable_adapted_look hab hH (hs' a) hl
  have m2 : Measurable fun σ => second c β p s h x hab (R σ) σ :=
    Record.measurable_adapted_look hab hH ((hs' a).mul (hs' c)) hl
  have m3 : Measurable fun σ => harmonic β p s h x hab (R σ) σ :=
    Record.measurable_adapted_look hab hH (((hs' a).pow 2).sub ((hs' b).pow 2)) hl
  have hc := constant_pos
  have hl0 := ceiling_nonneg N h
  obtain ⟨K, hK⟩ := h1.tame.bounded
  obtain ⟨K', hK'⟩ := h1.tame'.bounded
  obtain ⟨E, hE⟩ := Record.exists_bound hH.rexp
  have hK0 (σ : Vertex T → Spin N) : |w (outer a b σ)| ≤ |K| :=
    (hK _ (cube_outer σ)).trans (le_abs_self K)
  have hK1 (σ : Vertex T → Spin N) : |w' (outer a b σ)| ≤ |K'| :=
    (hK' _ (cube_outer σ)).trans (le_abs_self K')
  let P := constant / η * ceiling N h + η * |K'| ^ 2
  have hP : 0 ≤ P := by positivity
  let M := (2 * |K| + P) * |E|
  have hM : 0 ≤ 2 * |K| + P := by positivity
  have hE0 (σ : Vertex T → Spin N) : |Real.exp (H σ)| ≤ |E| := (hE σ).trans (le_abs_self E)
  have b1 (σ : Vertex T → Spin N) : |(outer a b ⁻¹' A).indicator
      (linear β p s h x hab ⟨hca, hcb⟩ R w) σ| ≤ 2 * |K| + P := by
    by_cases hσ : σ ∈ outer a b ⁻¹' A
    · rw [Set.indicator_of_mem hσ, linear, abs_mul, abs_mul]
      have e1 := Moderate.Site.abs_spin_le (σ (.inr x)) a
      have e2 := Moderate.Site.abs_spin_le (σ (.inr x)) c
      have e3 := abs_ratio p x hab hβ hs hs1 hh hh1 hca σ (hv σ hσ)
      have e4 : |outer a b σ (.inr x, ⟨c, hca, hcb⟩) -
          second c β p s h x hab (R σ) σ / first β p s h x hab (R σ) σ| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        change |(σ (.inr x)).val c| + _ ≤ 2
        linarith only [e2, e3]
      have e5 := mul_le_mul (mul_le_mul e1 e4 (abs_nonneg _) zero_le_one) (hK0 σ) (abs_nonneg _)
        (by norm_num)
      linarith only [e5, hP]
    · rw [Set.indicator_of_notMem hσ, abs_zero]
      exact hM
  have b2 (σ : Vertex T → Spin N) : |(outer a b ⁻¹' A).indicator
      (price β p s h x hab R η w') σ| ≤ 2 * |K| + P := by
    by_cases hσ : σ ∈ outer a b ⁻¹' A
    · have e1 := price_bounds p x hab hβ hs hs1 hh hh1 σ (hv σ hσ)
      have e2 := mul_le_mul_of_nonneg_left e1.2 (div_pos hc hη).le
      have e3 := mul_nonneg (div_pos hc hη).le e1.1
      have e4 : |(σ (.inr x)).val a ^ 2 - (σ (.inr x)).val b ^ 2| ≤ 1 := by
        have h3 := Moderate.Site.spin_sq_le (σ (.inr x)) a
        have h4 := Moderate.Site.spin_sq_le (σ (.inr x)) b
        rw [abs_le]
        constructor <;> linarith only [h3, h4, sq_nonneg ((σ (.inr x)).val a),
          sq_nonneg ((σ (.inr x)).val b)]
      have e5 : |w' (outer a b σ) ^ 2| ≤ |K'| ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK1 σ) 2
      have e6 : |η * (((σ (.inr x)).val a ^ 2 - (σ (.inr x)).val b ^ 2) *
          w' (outer a b σ) ^ 2)| ≤ η * |K'| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hη]
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        exact (mul_le_mul e4 e5 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [Set.indicator_of_mem hσ, price]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg e3]
      have e7 := abs_nonneg K
      change _ ≤ 2 * |K| + (constant / η * ceiling N h + η * |K'| ^ 2)
      linarith only [e2, e6, e7]
    · rw [Set.indicator_of_notMem hσ, abs_zero]
      exact hM
  have n1 : Measurable (linear β p s h x hab ⟨hca, hcb⟩ R w) :=
    ((hs' a).measurable.mul (((measurable_pi_apply _).comp ho).sub (m2.div m1))).mul
      (h1.tame.measurable.comp ho)
  have n2 : Measurable (price β p s h x hab R η w') :=
    (measurable_const.mul ((m1.pow_const 2).div m3)).add (measurable_const.mul
      ((((hs' a).pow 2).sub ((hs' b).pow 2)).measurable.mul
        ((h1.tame'.measurable.comp ho).pow_const 2)))
  have hz := LeeYang.partition_pos hH
  have h3 := integral_level_bound hab hR hl
    (Φ := fun σ => (outer a b ⁻¹' A).indicator (linear β p s h x hab ⟨hca, hcb⟩ R w) σ *
      Real.exp (H σ))
    (Ψ := fun σ => (outer a b ⁻¹' A).indicator (price β p s h x hab R η w') σ * Real.exp (H σ))
    ((n1.indicator hB).mul hH.rexp.measurable) ((n2.indicator hB).mul hH.rexp.measurable) (M := M)
    (fun σ => (abs_mul _ _).trans_le (mul_le_mul (b1 σ) (hE0 σ) (abs_nonneg _) hM))
    (fun σ => (abs_mul _ _).trans_le (mul_le_mul (b2 σ) (hE0 σ) (abs_nonneg _) hM))
    (fresh_visit p x hab hβ hs hs1 hh hh1 hca hcb hv hR hA h1 h2 hw hη)
  rw [mean, mean, abs_div, abs_of_pos hz]
  exact div_le_div_of_nonneg_right h3 hz.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
