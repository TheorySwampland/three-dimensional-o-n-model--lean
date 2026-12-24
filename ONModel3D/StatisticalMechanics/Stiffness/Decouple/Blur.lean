module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Swap
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Sense
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mean of a reading over a uniform spin at one site. It does not read this
spin, and it differs from the reading by at most the mean change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function
open Color
open Mark (Axes)
open scoped InnerProductSpace

variable {N : ℕ+} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x : Site}
  {Ψ : SpinConfiguration N → ℝ} {B q : ℝ}

/-- The mean of a reading over a uniform spin at x. -/
def blur (x : Site) (Ψ : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∫ u, Ψ (update σ x u) ∂sphereLaw N

theorem measurable_renewed (hΨ : Measurable Ψ) (x : Site) :
    Measurable fun p : SpinConfiguration N × Spin N => Ψ (update p.1 x p.2) := by
  have h := (hΨ.comp (continuous_replace (N := N) x).measurable).comp measurable_swap
  exact h

theorem measurable_blur (hΨ : Measurable Ψ) (x : Site) : Measurable (blur x Ψ) :=
  (measurable_renewed hΨ x).stronglyMeasurable.integral_prod_right.measurable

theorem abs_blur_le (hB : ∀ σ, |Ψ σ| ≤ B) (x : Site) (σ : SpinConfiguration N) :
    |blur x Ψ σ| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := sphereLaw N)
    (f := fun u => Ψ (update σ x u)) (.of_forall fun u => hB (update σ x u))
  rw [probReal_univ, mul_one] at h
  exact h

theorem cover_update (E : Axes N) (σ : SpinConfiguration N) (x : Site) (u : Spin N) :
    cover E (update (cover E σ) x u) = cover E (update σ x u) := by
  funext y
  by_cases h : y = x
  · subst h
    simp [cover]
  · have h1 := congrFun (cover_cover E σ) y
    simpa [cover, h] using h1

/-- The mean over a uniform spin does not read this spin. -/
theorem isBlind_blur (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B) (hc : ∀ σ, Ψ (cover E σ) = Ψ σ)
    (x : Site) : IsBlind E x (blur x Ψ) B where
  measurable := measurable_blur hΨ x
  bound := abs_blur_le hB x
  environment σ := by
    refine integral_congr_ae (.of_forall fun u => ?_)
    change Ψ (update (cover E σ) x u) = Ψ (update σ x u)
    rw [← hc, cover_update, hc]
  turn t σ := by
    refine integral_congr_ae (.of_forall fun u => ?_)
    change Ψ (update (swirlAt E x t σ) x u) = Ψ (update σ x u)
    rw [swirlAt, update_idem]

/-- The distance of a reading to its mean over one spin. -/
theorem integral_blur_sub_le (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B) (hq : 1 ≤ q) (x : Site) :
    ∫ σ, |Ψ σ - blur x Ψ σ| ^ q ∂ν.toMeasure ≤ change ν q Ψ x := by
  have hq0 : 0 ≤ q := by linarith
  have hm (σ : SpinConfiguration N) : Measurable fun u => Ψ (update σ x u) :=
    (measurable_renewed hΨ x).comp measurable_prodMk_left
  have hi (σ : SpinConfiguration N) : Integrable (fun u => Ψ (update σ x u)) (sphereLaw N) :=
    Integrable.of_bound (hm σ).aestronglyMeasurable B (.of_forall fun u => hB _)
  have hd (σ : SpinConfiguration N) : Measurable fun u => |Ψ (update σ x u) - Ψ σ| :=
    ((hm σ).sub_const _).abs
  have hdb (σ : SpinConfiguration N) (u : Spin N) : |Ψ (update σ x u) - Ψ σ| ≤ 2 * B :=
    abs_change_le hB (u, σ)
  have hr (σ : SpinConfiguration N) : Integrable (fun u => |Ψ (update σ x u) - Ψ σ| ^ q)
      (sphereLaw N) :=
    Integrable.of_bound ((hd σ).pow_const q).aestronglyMeasurable ((2 * B) ^ q)
      (.of_forall fun u => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hdb σ u) hq0)
  have h1 (σ : SpinConfiguration N) : |Ψ σ - blur x Ψ σ| ^ q ≤
      ∫ u, |Ψ (update σ x u) - Ψ σ| ^ q ∂sphereLaw N := by
    have h2 : |Ψ σ - blur x Ψ σ| ≤ ∫ u, |Ψ (update σ x u) - Ψ σ| ∂sphereLaw N := by
      have h3 : blur x Ψ σ - Ψ σ = ∫ u, (Ψ (update σ x u) - Ψ σ) ∂sphereLaw N := by
        rw [integral_sub (hi σ) (integrable_const _), integral_const, probReal_univ, one_smul]
        rfl
      rw [abs_sub_comm, h3]
      exact abs_integral_le_integral_abs
    refine (Real.rpow_le_rpow (abs_nonneg _) h2 hq0).trans ?_
    exact (convexOn_rpow hq).map_integral_le
      (continuousOn_id.rpow_const fun _ _ => .inr hq0) isClosed_Ici
        (.of_forall fun u => abs_nonneg _) (((hi σ).sub (integrable_const _)).abs) (hr σ)
  have h4 := change_eq (ν := ν) hΨ hB hq0 x
  have h5 : Integrable (fun σ => ∫ u, |Ψ (update σ x u) - Ψ σ| ^ q ∂sphereLaw N) ν.toMeasure :=
    h4.1.integral_prod_right
  refine integral_mono_of_nonneg (.of_forall fun σ => by positivity) h5 (.of_forall h1)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
