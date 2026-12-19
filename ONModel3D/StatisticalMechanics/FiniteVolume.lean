module

public import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Normalized finite volumes, with arbitrary exterior vectors and arbitrary exterior
spins for extending the sampled pattern to the infinite lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Λ : Finset Site}

/-- Independent uniform reference spins. -/
abbrev reference (N : ℕ+) (Λ : Finset Site) : Measure (Pattern N Λ) :=
  Measure.pi fun _ : ↥Λ => sphereLaw N

/-- The vector field used by the weight, allowing a nonunit boundary. -/
def field (Λ : Finset Site) (b : Site → SpinSpace N) (η : Pattern N Λ) (x : Site) :
    SpinSpace N := if hx : x ∈ Λ then (η ⟨x, hx⟩).val else b x

theorem continuous_fillRegion (Λ : Finset Site) :
    Continuous fun p : SpinConfiguration N × Pattern N Λ => fillRegion Λ p.1 p.2 := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ Λ
  · simp only [fillRegion, dite_eq_left hx]
    exact (continuous_apply _).comp continuous_snd
  · simp only [fillRegion, dite_eq_right hx]
    exact (continuous_apply _).comp continuous_fst

theorem continuous_fill (Λ : Finset Site) (σ : SpinConfiguration N) :
    Continuous (fillRegion Λ σ) :=
  (continuous_fillRegion Λ).comp (continuous_const.prodMk continuous_id)

theorem continuous_weight_param {X : Type*} [TopologicalSpace X]
    {t : X → ℝ} {b : X → Site → SpinSpace N} {η : X → Pattern N Λ}
    (ht : Continuous t) (hb : Continuous b) (hη : Continuous η) :
    Continuous fun p => weight (t p) Λ (b p) (η p) := by
  have hu (x : Site) : Continuous fun p => field Λ (b p) (η p) x := by
    by_cases hx : x ∈ Λ
    · simp only [field, dite_eq_left hx]
      exact continuous_subtypeVal.comp ((continuous_apply _).comp hη)
    · simp only [field, dite_eq_right hx]
      exact (continuous_apply _).comp hb
  exact (ht.mul (continuous_finsetSum (incidentBonds Λ) fun e _ =>
    (hu e.1).inner (𝕜 := ℝ) (hu (e.1 + Pi.single e.2 1)))).rexp

theorem continuous_weight (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) :
    Continuous (weight β Λ b) :=
  continuous_weight_param continuous_const continuous_const continuous_id

theorem integrable_weight (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) :
    Integrable (weight β Λ b) (reference N Λ) :=
  (continuous_weight β Λ b).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The partition function is strictly positive even for the empty volume. -/
theorem partition_pos (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) :
    0 < ∫ η, weight β Λ b η ∂reference N Λ := by
  unfold weight
  exact integral_exp_pos (integrable_weight β Λ b)

/-- Probability law on patterns realizing the quotient in `finiteExpectation`. -/
def patternLaw (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) :
    ProbabilityMeasure (Pattern N Λ) :=
  let Z := ∫ η, weight β Λ b η ∂reference N Λ
  ⟨(reference N Λ).withDensity (fun η => ENNReal.ofReal (weight β Λ b η / Z)), by
    constructor
    have hZ : 0 < Z := partition_pos β Λ b
    have hn : 0 ≤ᵐ[reference N Λ] fun η => weight β Λ b η / Z :=
      Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le hZ.le
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_weight β Λ b).div_const Z) hn,
      integral_div, div_self hZ.ne', ENNReal.ofReal_one]⟩

theorem integral_patternLaw (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N)
    (F : Pattern N Λ → ℝ) :
    ∫ η, F η ∂(patternLaw β Λ b).toMeasure = finiteExpectation β Λ b F := by
  let Z := ∫ η, weight β Λ b η ∂reference N Λ
  have hZ : 0 < Z := partition_pos β Λ b
  have hm : Measurable (fun η => ENNReal.ofReal (weight β Λ b η / Z)) :=
    ((continuous_weight β Λ b).div_const Z).measurable.ennreal_ofReal
  change (∫ η, F η ∂(reference N Λ).withDensity
    (fun η => ENNReal.ofReal (weight β Λ b η / Z))) =
    (∫ η, F η * weight β Λ b η ∂reference N Λ) / Z
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards with η
  have hw : 0 < weight β Λ b η := Real.exp_pos _
  rw [ENNReal.toReal_ofReal (div_pos hw hZ).le, smul_eq_mul, mul_comm, mul_div_assoc]

/-- Extend by `σ` outside the volume. Only `b` enters the energy. -/
def volumeLaw (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N)
    (σ : SpinConfiguration N) : ProbabilityMeasure (SpinConfiguration N) :=
  (patternLaw β Λ b).map (fillRegion Λ σ)

theorem integral_volumeLaw (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N)
    (σ : SpinConfiguration N) (F : C(SpinConfiguration N, ℝ)) :
    ∫ τ, F τ ∂(volumeLaw β Λ b σ).toMeasure =
      finiteExpectation β Λ b (fun η => F (fillRegion Λ σ η)) := by
  rw [volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill Λ σ).measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_patternLaw]

/-- Extending a free pattern arbitrarily beyond the cube does not affect the
eventual readings of a fixed observation. -/
theorem eventually_integral_free (β : ℝ) (σ : ℕ → SpinConfiguration N)
    (S : Finset Site) (F : C(Pattern N S, ℝ)) :
    (fun r => ∫ τ, observe F τ ∂(volumeLaw β (box r) 0 (σ r)).toMeasure) =ᶠ[atTop]
      (fun r => freeExpectation β r S F) := by
  filter_upwards [eventually_subset_box S] with r hr
  rw [integral_volumeLaw, freeExpectation, dite_eq_left hr]
  apply congrArg (finiteExpectation (N := N) β (box r) 0)
  funext η
  change F (fun i => fillRegion (box r) (σ r) η i.val) = _
  simp only [fillRegion, dite_eq_left (hr (Subtype.property _))]

theorem isFreeBoundaryState_iff_tendsto (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (σ : ℕ → SpinConfiguration N) :
    IsFreeBoundaryState β ν ↔
      Tendsto (fun r => volumeLaw β (box r) 0 (σ r)) atTop (𝓝 ν) := by
  rw [tendsto_iff_observe]
  exact forall_congr' fun S => forall_congr' fun F =>
    tendsto_congr' (eventually_integral_free β σ S F).symm

end QFTModel.ONModel3D.StatisticalMechanics
end
