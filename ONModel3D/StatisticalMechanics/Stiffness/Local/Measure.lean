module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Curvature
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Resample
import Mathlib.Tactic.Linarith

/-! Conditional expectations of local functions of the signs are measurable
functions of the environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram (LatticeBond)
open QFTModel.ONModel3D.StatisticalMechanics.Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {v : Option (Finset Site)} {A : Finset Site} {x y : Site}

theorem measurable_amplitude (u : SpinSpace N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => amplitude u σ x :=
  ((continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply x))).abs).measurable

theorem measurable_single (hβ : 0 ≤ β) (s : ℝ) (v : Option (Finset Site)) (u : SpinSpace N)
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Measurable fun σ : SpinConfiguration N =>
      ∫ ω, F ω ∂(single β s v (amplitude u σ)).toMeasure := by
  have hJ (e : LatticeBond) :
      Measurable fun σ : SpinConfiguration N => Frozen.bond β (amplitude u σ) e :=
    ((measurable_amplitude u _).mul (measurable_amplitude u _)).const_mul _
  have hg (x : Site) : Measurable fun σ : SpinConfiguration N => Frozen.site s (amplitude u σ) x :=
    (measurable_amplitude u x).const_mul _
  match v with
  | some Λ =>
    simp only [integral_some _ _ _ _ hF]
    exact Frozen.measurable_plus hJ hg Λ F
  | none =>
    exact Frozen.measurable_integral_state (A := SpinConfiguration N)
      (fun σ => Frozen.bond_nonneg hβ (amplitude_nonneg u σ)) hJ hg hF

/-- The indicator of given signs on a finite set. -/
def matching (c : ↥A → Bool) (ω : Site → Bool) : ℝ := if (fun i : ↥A => ω i.val) = c then 1 else 0

theorem continuous_matching (c : ↥A → Bool) : Continuous (matching c) := by
  have h : matching c = (fun b : ↥A → Bool => if b = c then (1 : ℝ) else 0) ∘
      fun ω i => ω i.val := rfl
  rw [h]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply i.val)

/-- The weight of given signs of both colours is a product. -/
theorem real_values (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (η : SpinConfiguration N)
    (c : (↥A → Bool) × (↥A → Bool)) : (pairLaw β s E v η).real (values A ⁻¹' {c}) =
      (∫ ω, matching c.1 ω ∂(single β s v (amplitude E.p η)).toMeasure) *
        ∫ ζ, matching c.2 ζ ∂(single β s v (amplitude E.q η)).toMeasure := by
  have hm : MeasurableSet (values A ⁻¹' {c}) :=
    (continuous_values A).measurable (measurableSet_singleton c)
  rw [← integral_indicator_one hm, pairLaw, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [matching, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, values, Prod.ext_iff,
    Pi.one_apply]
  by_cases h1 : (fun i : ↥A => p.1 i.val) = c.1 <;> by_cases h2 : (fun i : ↥A => p.2 i.val) = c.2 <;>
    simp [h1, h2]

/-- Conditional expectations depend measurably on the environment. -/
theorem measurable_pair (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (v : Option (Finset Site))
    {f : SpinConfiguration N → Tables → ℝ} (hf : ∀ σ, Reads A (f σ))
    (hm : ∀ p, Measurable fun σ => f σ p) :
    Measurable fun σ => ∫ p, f σ p ∂pairLaw β s E v σ := by
  simp only [fun σ => (hf σ).integral_eq (pairLaw β s E v σ), real_values]
  exact Finset.measurable_sum _ fun c _ => (hm _).mul
    ((measurable_single hβ s v E.p (continuous_matching c.1)).mul
      (measurable_single hβ s v E.q (continuous_matching c.2)))

theorem measurable_signCovariance (hβ : 0 ≤ β) (s : ℝ) (u : SpinSpace N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N => Frozen.signCovariance β s (amplitude u σ) x y :=
  (measurable_single hβ s none u ((Frozen.continuous_sign x).mul (Frozen.continuous_sign y))).sub
    ((measurable_single hβ s none u (Frozen.continuous_sign x)).mul
      (measurable_single hβ s none u (Frozen.continuous_sign y)))

theorem measurable_pairCovariance (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (x y : Site) :
    Measurable fun σ => pairCovariance β s E σ x y :=
  (measurable_signCovariance hβ s E.p x y).add (measurable_signCovariance hβ s E.q x y)

theorem integrable_pairCovariance (hβ : 0 ≤ β) (s : ℝ) (E : Axes N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (x y : Site) :
    Integrable (fun σ => pairCovariance β s E σ x y) ν.toMeasure := by
  refine Integrable.of_bound (measurable_pairCovariance hβ s E x y).aestronglyMeasurable 4
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (pairCovariance_nonneg hβ E σ x y)]
  have h (u : SpinSpace N) := Frozen.signCovariance_le (η := s) hβ (amplitude_nonneg u σ) x y
  exact (add_le_add (h E.p) (h E.q)).trans_eq (by norm_num)

theorem measurable_tension (β s : ℝ) (v : Option (Finset Site)) (u : SpinSpace N) (x : Site)
    (ω : Site → Bool) :
    Measurable fun σ : SpinConfiguration N => tension β s v (amplitude u σ) x ω := by
  refine ((Finset.measurable_sum _ fun y _ => ?_).const_mul β).const_add _ |>.const_mul _
  split_ifs
  exacts [(measurable_amplitude u y).mul_const _, measurable_const]

theorem measurable_score (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x : Site)
    (p : Tables) : Measurable fun σ => score β s E v x σ p :=
  ((measurable_amplitude E.p x).mul (measurable_tension β s v E.q x p.2)).sub
    ((measurable_amplitude E.q x).mul (measurable_tension β s v E.p x p.1))

theorem measurable_drift (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x : Site) :
    Measurable (drift β s E v x) :=
  measurable_pair hβ s E v (fun σ => reads_score β s E v x σ) (measurable_score β s E v x)

theorem reads_scoreSlope (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x y : Site)
    (σ : SpinConfiguration N) : Reads (star x ∪ star y) (scoreSlope β s E v x y σ) := by
  intro p q h
  have hx := h x (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hy := h y (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have h1 (a : Site → ℝ) (ω ω' : Site → Bool) (h0 : ∀ z ∈ star x, ω z = ω' z) :
      tension β s v a x ω = tension β s v a x ω' := by
    unfold tension
    rw [h0 x (Finset.mem_insert_self _ _),
      Finset.sum_congr rfl fun z hz => by rw [h0 z (Finset.mem_insert_of_mem hz)]]
  unfold scoreSlope
  rw [h1 _ p.1 q.1 fun z hz => (h z (Finset.mem_union_left _ hz)).1,
    h1 _ p.2 q.2 fun z hz => (h z (Finset.mem_union_left _ hz)).2, hx.1, hx.2, hy.1, hy.2]

theorem measurable_curvature (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (v : Option (Finset Site))
    (x y : Site) : Measurable (curvature β s E v x y) := by
  refine (measurable_pair hβ s E v (fun σ => reads_scoreSlope β s E v x y σ) fun p => ?_).add
    ((measurable_pair hβ s E v (A := star x ∪ star y) (fun σ =>
      ((reads_score β s E v x σ).mono Finset.subset_union_left).map₂
        ((reads_score β s E v y σ).mono Finset.subset_union_right) (· * ·)) fun p =>
          (measurable_score β s E v x p).mul (measurable_score β s E v y p)).sub
      ((measurable_drift hβ s E v x).mul (measurable_drift hβ s E v y)))
  have ha (u : SpinSpace N) (z : Site) := measurable_amplitude u z
  refine Measurable.add ?_ ?_
  · split_ifs
    · exact (((ha E.q x).mul (measurable_tension β s v E.q x p.2)).neg).sub
        ((ha E.p x).mul (measurable_tension β s v E.p x p.1))
    · exact measurable_const
  · split_ifs
    · exact ((((ha E.p x).mul (ha E.p y)).mul_const _).add
        (((ha E.q x).mul (ha E.q y)).mul_const _)).const_mul β
    · exact measurable_const

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
