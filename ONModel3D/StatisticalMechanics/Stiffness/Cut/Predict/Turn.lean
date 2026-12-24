module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Density
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Turn
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-! The derivative of the mean over the exterior of a finite set under the
rotation of one spin of the set. It is the mean of the exterior spins next to
the site, tested by the velocity of the rotating spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (swirl swirlAt)
open Directional (adjacent)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {S : Finset Site}
  {F : SpinConfiguration N → ℝ} {x : Site}

/-- The velocity of a vector which rotates from the first axis to the second. -/
def spinRate (E : Axes N) (v : SpinSpace N) : SpinSpace N :=
  E.join 0 (-⟪E.q, v⟫_ℝ) ⟪E.p, v⟫_ℝ

theorem spinRate_eq (E : Axes N) (v : SpinSpace N) :
    spinRate E v = -⟪E.q, v⟫_ℝ • E.p + ⟪E.p, v⟫_ℝ • E.q := by
  simp [spinRate, Axes.join, Axes.base]

theorem norm_spinRate_le (E : Axes N) (v : Spin N) : ‖spinRate E v.val‖ ≤ 1 := by
  have h1 := E.norm_sq_join 0 (-⟪E.q, v.val⟫_ℝ) ⟪E.p, v.val⟫_ℝ
  have h2 := E.radius_sq v.val
  have h3 := pow_le_one₀ (n := 2) (E.radius_nonneg _) (E.radius_le_one v)
  have h4 : E.base (0 : SpinSpace N) = 0 := by simp [Axes.base]
  rw [h4, norm_zero] at h1
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  rw [spinRate]
  linarith

theorem continuous_spinRate (E : Axes N) : Continuous (spinRate E) := by
  simp only [funext (spinRate_eq E)]
  fun_prop

theorem hasDerivAt_swirl (E : Axes N) (v : Spin N) (θ : ℝ) :
    HasDerivAt (fun t => (swirl E t v).val) (spinRate E (swirl E θ v).val) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have h1 := ((hc.const_mul ⟪E.p, v.val⟫_ℝ).sub (hs.const_mul ⟪E.q, v.val⟫_ℝ)).smul_const E.p
  have h2 := ((hs.const_mul ⟪E.p, v.val⟫_ℝ).add (hc.const_mul ⟪E.q, v.val⟫_ℝ)).smul_const E.q
  refine ((h1.const_add (E.base v.val)).add h2).congr_deriv ?_
  rw [spinRate_eq, show ⟪E.q, (swirl E θ v).val⟫_ℝ = _ from E.q_join _ _ _,
    show ⟪E.p, (swirl E θ v).val⟫_ℝ = _ from E.p_join _ _ _]
  congr 2 <;> ring

/-- The bonds from `x` to the exterior, tested by a vector at `x`. -/
def tug (S : Finset Site) (x : Site) (v : SpinSpace N) (τ : SpinConfiguration N) : ℝ :=
  ∑ y ∈ adjacent x \ S, ⟪v, (τ y).val⟫_ℝ

theorem continuous_tug (S : Finset Site) (x : Site) :
    Continuous fun p : SpinSpace N × SpinConfiguration N => tug S x p.1 p.2 :=
  continuous_finsetSum _ fun y _ => continuous_fst.inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp ((continuous_apply y).comp continuous_snd))

theorem continuous_tug_right (S : Finset Site) (x : Site) (v : SpinSpace N) :
    Continuous fun τ => tug S x v τ := by
  have h : Continuous fun τ : SpinConfiguration N => (v, τ) :=
    continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (continuous_tug S x).comp h

theorem abs_tug_le (S : Finset Site) (x : Site) {v : SpinSpace N} (hv : ‖v‖ ≤ 1)
    (τ : SpinConfiguration N) : |tug S x v τ| ≤ 6 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans ?_)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_eq_of_mem_sphere (τ y), mul_one]
    exact hv
  · rw [nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Directional.card_adjacent x)

theorem link_swirlAt (E : Axes N) (hx : x ∈ S) (θ : ℝ) (σ τ : SpinConfiguration N) :
    link S (swirlAt E x θ σ) τ = tug S x (swirl E θ (σ x)).val τ +
      ∑ z ∈ S.erase x, ∑ y ∈ adjacent z \ S, ⟪(σ z).val, (τ y).val⟫_ℝ := by
  rw [link, ← Finset.add_sum_erase S _ hx]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun z hz => ?_)
  · rw [Walk.swirlAt_self]
    rfl
  · rw [Walk.swirlAt_of_ne (Finset.ne_of_mem_erase hz)]

theorem hasDerivAt_link (E : Axes N) (hx : x ∈ S) (θ : ℝ) (σ τ : SpinConfiguration N) :
    HasDerivAt (fun t => link S (swirlAt E x t σ) τ)
      (tug S x (spinRate E (swirl E θ (σ x)).val) τ) θ := by
  simp only [link_swirlAt E hx]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun y _ => ?_)
  exact ((hasDerivAt_swirl E (σ x) θ).inner ℝ (hasDerivAt_const θ (τ y).val)).congr_deriv (by simp)

theorem hasDerivAt_crossWeight (E : Axes N) (hx : x ∈ S) (θ : ℝ) (σ τ : SpinConfiguration N) :
    HasDerivAt (fun t => crossWeight β S (swirlAt E x t σ) τ)
      (crossWeight β S (swirlAt E x θ σ) τ *
        (β * tug S x (spinRate E (swirl E θ (σ x)).val) τ)) θ := by
  refine ((((hasDerivAt_link E hx θ σ τ).const_mul β).exp).div_const
    (normalizer β S τ)).congr_deriv ?_
  rw [crossWeight]
  ring

/-- Differentiation under the integral over the exterior. -/
theorem hasDerivAt_tilt (hF : Continuous F) (E : Axes N) (hx : x ∈ S) (σ : SpinConfiguration N) :
    HasDerivAt (fun t => tilt β ν S F (swirlAt E x t σ))
      (β * tilt β ν S (fun τ => F τ * tug S x (spinRate E (σ x).val) τ) σ) 0 := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_crossWeight (N := N) β S).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB σ trivial)
  let G' (t : ℝ) (τ : SpinConfiguration N) : ℝ := F τ * (crossWeight β S (swirlAt E x t σ) τ *
    (β * tug S x (spinRate E (swirl E t (σ x)).val) τ))
  have hc (t : ℝ) : Continuous fun τ => F τ * crossWeight β S (swirlAt E x t σ) τ :=
    hF.mul (continuous_crossWeight_right β S _)
  have hc' (t : ℝ) : Continuous (G' t) :=
    hF.mul ((continuous_crossWeight_right β S _).mul (continuous_const.mul (continuous_tug_right S x _)))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν.toMeasure)
    (F := fun t τ => F τ * crossWeight β S (swirlAt E x t σ) τ) (F' := G') (x₀ := (0:ℝ))
    (s := Set.univ) (bound := fun _ => B * (C * (|β| * 6))) univ_mem
    (.of_forall fun t => (hc t).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (.of_compactSpace _)) (hc' 0).aestronglyMeasurable
    (.of_forall fun τ t _ => ?_) (integrable_const _)
    (.of_forall fun τ t _ => (hasDerivAt_crossWeight E hx t σ τ).const_mul (F τ))).2
  · refine h.congr_deriv ?_
    rw [tilt, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun τ => ?_)
    simp only [G', Local.swirlAt_zero, Walk.swirl_zero, crossWeight]
    ring
  · have h1 := hC (swirlAt E x t σ, τ) trivial
    have h2 := abs_tug_le S x (norm_spinRate_le E (swirl E t (σ x))) τ
    simp only [G', norm_mul, Real.norm_eq_abs] at h1 ⊢
    exact mul_le_mul (hB τ trivial) (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      (by positivity) ((abs_nonneg _).trans h1)) (by positivity) hB0

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
