module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantMean
import Mathlib.Tactic.FunProp

/-! The linear term of one visit in the mean over the past, moderate.md, section 四. The
constant is absolute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Record (fresh Levels)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b)
  (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (hca : c ≠ a) (hcb : c ≠ b) {R : (Vertex T → Spin N) → Finset (Vertex T)}

variable (β s h) in
/-- The linear term of a visit. -/
def linear (hc : c ≠ a ∧ c ≠ b) (R : (Vertex T → Spin N) → Finset (Vertex T))
    (w : Table (Vertex T) (Residual a b) → ℝ) (σ : Vertex T → Spin N) : ℝ :=
  (σ (.inr x)).val a * (outer a b σ (.inr x, ⟨c, hc⟩) -
    second c β p s h x hab (R σ) σ / first β p s h x hab (R σ) σ) * w (outer a b σ)

variable (β s h) in
/-- The price of the linear term. -/
def price (R : (Vertex T → Spin N) → Finset (Vertex T)) (η : ℝ)
    (w' : Table (Vertex T) (Residual a b) → ℝ) (σ : Vertex T → Spin N) : ℝ :=
  Real.exp 64 / (η * first β p s h x hab (R σ) σ ^ 2) +
    η * (((σ (.inr x)).val a ^ 2 - (σ (.inr x)).val b ^ 2) * w' (outer a b σ) ^ 2)

/-- A function of one coordinate after the past is fixed. -/
theorem smooth_section {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    {κ : I × C} {w w' : Table I C → ℝ} (h : Smooth κ w w') (z : Table I C) (y : ℝ) :
    HasDerivAt (fun t => w (Function.update z κ t)) (w' (Function.update z κ y)) y := by
  have h1 := h.deriv (Function.update z κ y)
  simpa only [Function.update_idem, Function.update_self] using h1

variable (hv : ∀ σ, .inr x ∉ R σ) (hR : Adapted a b R) (hl : Levels R)
  {A : Set (Table (Vertex T) (Residual a b))} (hm : MeasurableSet A)
  (hA : ∀ σ τ : Vertex T → Spin N, (∀ i ∈ R σ, spinProj a b (σ i) = spinProj a b (τ i)) →
    (outer a b τ ∈ A ↔ outer a b σ ∈ A))
  {w w' w'' : Table (Vertex T) (Residual a b) → ℝ}
  (h1 : Smooth (.inr x, ⟨c, hca, hcb⟩) w w') (h2 : Smooth (.inr x, ⟨c, hca, hcb⟩) w' w'')
  (hw : ∀ σ : Vertex T → Spin N, outer a b σ ∈ A → ∀ z' : Table (Vertex T) (Residual a b),
    (∀ i ∈ R σ, ∀ k, outer a b σ (i, k) = z' (i, k)) →
      outer a b σ (.inr x, ⟨c, hca, hcb⟩) = z' (.inr x, ⟨c, hca, hcb⟩) →
        w (outer a b σ) = w z' ∧ w' (outer a b σ) = w' z')
  {η : ℝ} (hη : 0 < η)

include hβ hs hs1 hh hh1 hv hR hA h1 h2 hw hη in
theorem fresh_visit (σ : Vertex T → Spin N) :
    |∫ q, (outer a b ⁻¹' A).indicator (linear β p s h x hab ⟨hca, hcb⟩ R w)
        (graft hab (R σ) σ q.1 q.2) *
          Real.exp (pendantAction β p a b s h (graft hab (R σ) σ q.1 q.2)) ∂fresh (Vertex T) N| ≤
      ∫ q, (outer a b ⁻¹' A).indicator (price β p s h x hab R η w') (graft hab (R σ) σ q.1 q.2) *
        Real.exp (pendantAction β p a b s h (graft hab (R σ) σ q.1 q.2)) ∂fresh (Vertex T) N := by
  let κ : Vertex T × Residual a b := (.inr x, ⟨c, hca, hcb⟩)
  have hg (q : (Vertex T → Spin N) × (Vertex T → Circle)) (i : Vertex T) (hi : i ∈ R σ) :
      spinProj a b (σ i) = spinProj a b (graft hab (R σ) σ q.1 q.2 i) :=
    (Record.spinProj_graft hab hi σ q.1 q.2).symm
  have hr (q : (Vertex T → Spin N) × (Vertex T → Circle)) : R (graft hab (R σ) σ q.1 q.2) = R σ :=
    hR σ _ (hg q)
  by_cases hσ : outer a b σ ∈ A
  · have hq (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        graft hab (R σ) σ q.1 q.2 ∈ outer a b ⁻¹' A := (hA σ _ (hg q)).mpr hσ
    let f (y : ℝ) : ℝ := w (Function.update (outer a b σ) κ y)
    let f' (y : ℝ) : ℝ := w' (Function.update (outer a b σ) κ y)
    have hd (y : ℝ) : HasDerivAt f (f' y) y := smooth_section h1 _ y
    have hf : Continuous f' := continuous_iff_continuousAt.mpr fun y =>
      (smooth_section h2 (outer a b σ) y).continuousAt
    have hu (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        w (outer a b (graft hab (R σ) σ q.1 q.2)) =
            f ((graft hab (R σ) σ q.1 q.2 (.inr x)).val c) ∧
          w' (outer a b (graft hab (R σ) σ q.1 q.2)) =
            f' ((graft hab (R σ) σ q.1 q.2 (.inr x)).val c) := by
      refine hw _ (hq q) _ (fun i hi k => ?_) ?_
      · rw [hr] at hi
        have hn : (i, k) ≠ κ := fun he => hv σ (by
          have h3 : i = .inr x := congrArg Prod.fst he
          rwa [h3] at hi)
        rw [Function.update_of_ne hn]
        exact congrArg (fun u : Disc a b => u.val k) (hg q i hi).symm
      · exact (Function.update_self κ _ (outer a b σ)).symm
    have h3 := fresh_bound p x hab σ (hv σ) hβ hs hs1 hh hh1 hca hcb hd hf hη
    have e1 (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        first β p s h x hab (R σ) (graft hab (R σ) σ q.1 q.2) = first β p s h x hab (R σ) σ :=
      (Record.known_look hab).graft hab σ q.1 q.2
    have e2 (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        second c β p s h x hab (R σ) (graft hab (R σ) σ q.1 q.2) =
          second c β p s h x hab (R σ) σ := (Record.known_look hab).graft hab σ q.1 q.2
    simp only [Set.indicator_of_mem (hq _), linear, price, hr, e1, e2, (hu _).1, (hu _).2]
    exact h3
  · have hq (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        graft hab (R σ) σ q.1 q.2 ∉ outer a b ⁻¹' A := fun h3 => hσ ((hA σ _ (hg q)).mp h3)
    simp only [Set.indicator_of_notMem (hq _), zero_mul, integral_zero, abs_zero, le_refl]

include hβ hs hs1 hh hh1 hca in
theorem abs_ratio_le (hv : ∀ σ, .inr x ∉ R σ) (σ : Vertex T → Spin N) :
    |second c β p s h x hab (R σ) σ / first β p s h x hab (R σ) σ| ≤ 1 := by
  have hX : 0 < first β p s h x hab (R σ) σ :=
    Site.level_pos p x hab σ (hv σ) hβ hs hs1 hh hh1
  rw [abs_div, abs_of_pos hX, div_le_one hX]
  exact Site.abs_cross_le p x hab σ (hv σ) hβ hs hs1 hh.le hh1 hca.symm

include hβ hs hs1 hh hh1 hv hR hl hm hA h1 h2 hw hη in
/-- The linear term of a visit against its price, in the mean over all configurations. -/
theorem mean_visit {l : ℝ} (hl0 : 0 < l)
    (hx : ∀ σ : Vertex T → Spin N, outer a b σ ∈ A → l ≤ first β p s h x hab (R σ) σ) :
    |mean (pendantAction β p a b s h)
        ((outer a b ⁻¹' A).indicator (linear β p s h x hab ⟨hca, hcb⟩ R w))| ≤
      mean (pendantAction β p a b s h)
        ((outer a b ⁻¹' A).indicator (price β p s h x hab R η w')) := by
  let H := pendantAction (N := N) β p a b s h
  have hH : Continuous H := Site.continuous_pendant β p s h
  have hs' (k : Fin N) : Continuous fun τ : Vertex T → Spin N => (τ (.inr x)).val k :=
    (Site.continuous_spin k).comp (continuous_apply (Sum.inr x))
  have ho := (continuous_outer (I := Vertex T) a b).measurable
  have hB : MeasurableSet (outer a b ⁻¹' A) := ho hm
  have m1 : Measurable fun σ => first β p s h x hab (R σ) σ :=
    Record.measurable_adapted_look hab hH (hs' a) hl
  have m2 : Measurable fun σ => second c β p s h x hab (R σ) σ :=
    Record.measurable_adapted_look hab hH ((hs' a).mul (hs' c)) hl
  obtain ⟨K, hK⟩ := h1.tame.bounded
  obtain ⟨K', hK'⟩ := h1.tame'.bounded
  obtain ⟨E, hE⟩ := Record.exists_bound hH.rexp
  have hK0 (σ : Vertex T → Spin N) : |w (outer a b σ)| ≤ |K| :=
    (hK _ (cube_outer σ)).trans (le_abs_self K)
  have hK1 (σ : Vertex T → Spin N) : |w' (outer a b σ)| ≤ |K'| :=
    (hK' _ (cube_outer σ)).trans (le_abs_self K')
  let P := Real.exp 64 / (η * l ^ 2) + η * |K'| ^ 2
  have hP : 0 ≤ P := by positivity
  let M := (2 * |K| + P) * |E|
  have hM : 0 ≤ 2 * |K| + P := by positivity
  have hE0 (σ : Vertex T → Spin N) : |Real.exp (H σ)| ≤ |E| := (hE σ).trans (le_abs_self E)
  have b1 (σ : Vertex T → Spin N) : |(outer a b ⁻¹' A).indicator
      (linear β p s h x hab ⟨hca, hcb⟩ R w) σ| ≤ 2 * |K| + P := by
    by_cases hσ : σ ∈ outer a b ⁻¹' A
    · rw [Set.indicator_of_mem hσ, linear, abs_mul, abs_mul]
      have e1 := Site.abs_spin_le (σ (.inr x)) a
      have e2 := Site.abs_spin_le (σ (.inr x)) c
      have e3 := abs_ratio_le p x hab hβ hs hs1 hh hh1 hca hv σ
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
    · have e1 := hx σ hσ
      have e2 : Real.exp 64 / (η * first β p s h x hab (R σ) σ ^ 2) ≤
          Real.exp 64 / (η * l ^ 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hη (pow_pos hl0 2))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le e1 2) hη.le)
      have e3 : 0 ≤ Real.exp 64 / (η * first β p s h x hab (R σ) σ ^ 2) := by positivity
      have e4 : |(σ (.inr x)).val a ^ 2 - (σ (.inr x)).val b ^ 2| ≤ 1 := by
        have h3 := Site.spin_sq_le (σ (.inr x)) a
        have h4 := Site.spin_sq_le (σ (.inr x)) b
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
      change _ ≤ 2 * |K| + (Real.exp 64 / (η * l ^ 2) + η * |K'| ^ 2)
      linarith only [e2, e6, e7]
    · rw [Set.indicator_of_notMem hσ, abs_zero]
      exact hM
  have n1 : Measurable (linear β p s h x hab ⟨hca, hcb⟩ R w) :=
    ((hs' a).measurable.mul (((measurable_pi_apply _).comp ho).sub (m2.div m1))).mul
      (h1.tame.measurable.comp ho)
  have n2 : Measurable (price β p s h x hab R η w') :=
    (measurable_const.div (measurable_const.mul (m1.pow_const 2))).add (measurable_const.mul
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

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
