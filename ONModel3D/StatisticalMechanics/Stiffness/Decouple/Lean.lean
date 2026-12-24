module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Bessel
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Exchange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The local functions of conditional mean zero at two sites are orthogonal
unless the sites are equal or neighbours. Their pairings with one function are
therefore small on average over a box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function

variable {N : ℕ+} {β : ℝ} {x y : Site} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A : Spin N → ℝ} {Ψ : SpinConfiguration N → ℝ} {B : ℝ}

/-- The ends of the bonds at x. -/
def around (x : Site) : Finset Site :=
  (incidentBonds {x}).image Prod.fst ∪ (incidentBonds {x}).image target

theorem card_around_le (x : Site) : (around x).card ≤ 12 := by
  have h := card_incident_singleton x
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
    Finset.card_image_le).trans (by omega))

theorem mem_around_self (x : Site) : x ∈ around x := by
  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, 0), ?_, rfl⟩)
  exact mem_incident.mpr (.inl (Finset.mem_singleton_self x))

theorem tie_congr {σ τ : SpinConfiguration N} (h : ∀ z ∈ around x, σ z = τ z) (u : Spin N) :
    tie x u σ = tie x u τ := by
  have hs {z : Site} (hz : z ∈ around x) : update σ x u z = update τ x u z := by
    by_cases he : z = x
    · subst he
      simp
    · rw [update_of_ne he, update_of_ne he]
      exact h z hz
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
    hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]

theorem lean_update (h : x ∉ around y) (β : ℝ) (A : Spin N → ℝ) (σ : SpinConfiguration N)
    (w : Spin N) : lean β y A (update σ x w) = lean β y A σ := by
  have h1 {z : Site} (hz : z ∈ around y) : update σ x w z = σ z := by
    have hn : z ≠ x := fun he => h (he ▸ hz)
    exact update_of_ne hn _ _
  have h2 (u : Spin N) : tie y u (update σ x w) = tie y u σ := tie_congr (fun z hz => h1 hz) u
  simp only [lean, odds, h2, h1 (mem_around_self y)]

theorem measurable_lean (β : ℝ) (x : Site) (hA : Measurable A) : Measurable (lean β x A) := by
  have h : Measurable fun p : Spin N × SpinConfiguration N =>
      odds β x p.1 p.2 * order (A (p.2 x)) (A p.1) :=
    (continuous_odds β x).measurable.mul (measurable_compare hA x)
  exact (h.stronglyMeasurable.integral_prod_left' (μ := sphereLaw N)).measurable

theorem abs_lean_le (β : ℝ) (x : Site) (A : Spin N → ℝ) (σ : SpinConfiguration N) :
    |lean β x A σ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le (μ := sphereLaw N)
    (f := fun u => odds β x u σ * order (A (σ x)) (A u)) (g := fun u => odds β x u σ)
    (integrable_sphere (continuous_odds_left β x σ)) (Eventually.of_forall fun u => ?_)
  · rw [integral_odds] at h
    exact h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (odds_pos β x u σ)]
  exact mul_le_of_le_one_right (odds_pos β x u σ).le (abs_order_le _ _)

/-- The conditional mean of the local function vanishes. -/
theorem integral_mul_lean_zero (hg : IsGibbsState β ν) (hA : Measurable A) (hΨ : Measurable Ψ)
    (hΨB : ∀ σ, |Ψ σ| ≤ B) (h : ∀ σ w, Ψ (update σ x w) = Ψ σ) :
    ∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure = 0 := by
  let F (p : Spin N × SpinConfiguration N) := Ψ p.2 * order (A (p.2 x)) (A p.1)
  have h1 : ∫ p, F p ∂renewal β x ν = ∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure :=
    integral_mul_lean β x hA hΨ hΨB
  have h2 := integral_swap hg x (F := F) ((hΨ.comp measurable_snd).mul (measurable_compare hA x))
  have h3 : (fun p => F (swap x p)) = fun p => -F p := by
    funext p
    simp only [F, swap, update_self, h]
    rw [order_swap (A (p.2 x)) (A p.1)]
    ring
  rw [h3, integral_neg, h1] at h2
  linarith

/-- The pairings of a reading with the local functions of a box. -/
theorem sum_abs_lean_le (hg : IsGibbsState β ν) (hA : Measurable A) (hΨ : Measurable Ψ)
    (hΨB : ∀ σ, |Ψ σ| ≤ B) (s : Finset Site) :
    (∑ x ∈ s, |∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure|) ^ 2 ≤
      (∫ σ, Ψ σ ^ 2 ∂ν.toMeasure) * (12 * s.card) := by
  classical
  let c (x : Site) := ∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure
  let ε (x : Site) : ℝ := if 0 ≤ c x then 1 else -1
  let f (x : Site) (σ : SpinConfiguration N) := ε x * lean β x A σ
  let w (x y : Site) : ℝ := if x ∈ around y ∧ y ∈ around x then 1 else 0
  have hε (x : Site) : |ε x| = 1 := by
    simp only [ε]
    split_ifs <;> simp
  have hεc (x : Site) : ε x * c x = |c x| := by
    simp only [ε]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hm (x : Site) : Measurable (lean β x A) := measurable_lean β x hA
  have hf (x : Site) : MemLp (f x) 2 ν.toMeasure :=
    MemLp.of_bound ((hm x).const_mul _).aestronglyMeasurable 1 (Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_mul, hε, one_mul]
      exact abs_lean_le β x A σ)
  have h1 (x : Site) : ∫ σ, Ψ σ * f x σ ∂ν.toMeasure = |c x| := by
    rw [← hεc, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only [f]; ring)
  have h0 (x y : Site) (h : x ∉ around y) :
      ∫ σ, lean β y A σ * lean β x A σ ∂ν.toMeasure = 0 :=
    integral_mul_lean_zero hg hA (hm y) (abs_lean_le β y A) fun σ u => lean_update h β A σ u
  have h2 (x y : Site) : ∫ σ, f x σ * f y σ ∂ν.toMeasure =
      ε x * ε y * ∫ σ, lean β y A σ * lean β x A σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only [f]; ring)
  have h3 (x y : Site) : |∫ σ, f x σ * f y σ ∂ν.toMeasure| ≤ w x y * (1 * 1) := by
    rw [h2, abs_mul, abs_mul, hε, hε, one_mul, one_mul, mul_one]
    by_cases hx : x ∈ around y
    · by_cases hy : y ∈ around x
      · simp only [w, hx, hy, and_self, ite_true]
        have h := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (C := 1)
          (f := fun σ => lean β y A σ * lean β x A σ) (Eventually.of_forall fun σ => ?_)
        · rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_lean_le β x A σ)).trans
          (abs_lean_le β y A σ)
      · have := h0 y x hy
        simp only [mul_comm (lean β x A _)] at this
        rw [this, abs_zero]
        simp only [w]
        split_ifs <;> norm_num
    · rw [h0 x y hx, abs_zero]
      simp only [w]
      split_ifs <;> norm_num
  have h4 := bessel_le (μ := ν.toMeasure) (s := s) (Φ := Ψ) (f := f) (w := w) (m := fun _ => 1)
    (Λ := 12) (MemLp.of_bound hΨ.aestronglyMeasurable B (Eventually.of_forall hΨB))
    (fun x _ => hf x) (fun x _ y _ => by
      simp only [w]
      split_ifs <;> norm_num) (fun x y => by simp only [w, and_comm]) (fun x _ => ?_)
    fun x _ y _ => h3 x y
  · simp only [h1] at h4
    simpa using h4
  · have h5 : ∑ y ∈ s, w x y ≤ ∑ y ∈ around x, 1 := by
      simp only [w]
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => zero_le_one
      exact (Finset.mem_filter.mp hy).2.2
    refine h5.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_around_le x

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
