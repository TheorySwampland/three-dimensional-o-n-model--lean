module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Identify
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Sparse
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Linarith

/-! The law with positive exterior signs is a version of the conditional law
given the orthogonal projection. In particular the conditional expectation of
a bounded reading of the signs is its expectation in the frozen Ising model,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

open ProbabilityTheory
open scoped ProbabilityTheory

/-- The events seen by the orthogonal projection. -/
abbrev projected (u : Spin N) : MeasurableSpace (SpinConfiguration N) :=
  MeasurableSpace.comap (projection u) inferInstance

theorem projected_le (u : Spin N) :
    projected u ≤ (inferInstance : MeasurableSpace (SpinConfiguration N)) :=
  (continuous_projection u).measurable.comap_le

/-- The absolute heights and the projection determine the same events. -/
theorem measurable_positive (u : Spin N) :
    Measurable[projected u, inferInstance] (positive u) := by
  let f (σ : SpinConfiguration N) (x : Site) := (σ x).val
  have hf : Continuous f := continuous_pi (continuous_spin N)
  have hi : Function.Injective f := fun _ _ h => funext fun x => Subtype.ext (congrFun h x)
  let g (v : Site → SpinSpace N) (x : Site) := v x + Real.sqrt (1 - ‖v x‖^2) • u.val
  have hg : Continuous g := continuous_pi fun x =>
    (continuous_apply x).add ((Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_apply x).norm.pow 2))).smul continuous_const)
  have hc : f ∘ positive u = g ∘ projection u := by
    funext σ x
    change (upper u (σ x)).val = _
    rw [upper_val, foot_abs]
    rfl
  refine (@MeasurableEmbedding.measurable_comp_iff _ _ _ (projected u) _ _ _ _
    (hf.isClosedEmbedding hi).measurableEmbedding).mp ?_
  rw [hc]
  exact hg.measurable.comp (comap_measurable (projection u))

/-- The conditional law as a kernel. -/
def frozenKernel (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) :
    Kernel (SpinConfiguration N) (SpinConfiguration N) :=
  ⟨fun σ => (frozenLaw u β e H σ).toMeasure,
    Measure.measurable_of_measurable_coe _ (measurable_frozenLaw u hβ e H)⟩

instance (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) :
    IsMarkovKernel (frozenKernel u hβ e H) := ⟨fun σ => (frozenLaw u β e H σ).property⟩

theorem IsSelectedState.comp_eq (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) : frozenKernel u hβ.le e H ∘ₘ ν.toMeasure = ν.toMeasure :=
  congrArg ProbabilityMeasure.toMeasure (hν.replaced_eq hβ u hu)

theorem IsSelectedState.integral_eq (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure ∂ν.toMeasure := by
  have h := hν.comp_eq hβ u hu
  have hF' : Integrable F (frozenKernel u hβ.le e H ∘ₘ ν.toMeasure) := by rwa [h]
  have hi : (∫ σ, F σ ∂(frozenKernel u hβ.le e H ∘ₘ ν.toMeasure)) =
      ∫ σ, ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure ∂ν.toMeasure := by
    rw [Measure.comp_eq_comp_const_apply] at hF' ⊢
    exact Kernel.integral_comp hF'
  rwa [h] at hi

theorem ae_projection (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (σ : SpinConfiguration N) :
    ∀ᵐ τ ∂(frozenLaw u β e H σ).toMeasure, projection u τ = projection u σ := by
  rw [frozenLaw, ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff (continuous_paint_right u σ).measurable.aemeasurable ?_).mpr
    (ae_of_all _ (projection_paint u σ))
  exact (isClosed_eq (continuous_projection u) continuous_const).measurableSet

theorem integral_frozen_measurable (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ)
    (σ : SpinConfiguration N) {F : SpinConfiguration N → ℝ} (hF : Measurable F) :
    (∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) =
      ∫ ω, F (paint u σ ω) ∂(law β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)).toMeasure := by
  rw [frozenLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map (continuous_paint_right u σ).measurable.aemeasurable hF.aestronglyMeasurable

theorem stronglyMeasurable_frozen (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    {F : SpinConfiguration N → ℝ} (hF : Measurable F) :
    StronglyMeasurable[projected u] fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure := by
  have h : StronglyMeasurable fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure :=
    StronglyMeasurable.integral_kernel (κ := frozenKernel u hβ e H) hF.stronglyMeasurable
  have he : (fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) =
      (fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) ∘ positive u := by
    funext σ
    exact congrArg (fun μ : ProbabilityMeasure (SpinConfiguration N) => ∫ τ, F τ ∂μ.toMeasure)
      (frozenLaw_of_projection (projection_positive u σ) β e H).symm
  rw [he]
  exact h.comp_measurable (measurable_positive u)

/-- The frozen law gives the conditional expectation at fixed projection. -/
theorem IsSelectedState.condExp_eq (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) {F : SpinConfiguration N → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ σ, |F σ| ≤ B) :
    (fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) =ᵐ[ν.toMeasure]
      ν.toMeasure[F | projected u] := by
  have hi : Integrable F ν.toMeasure := .of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)
  have hm := stronglyMeasurable_frozen u hβ.le e H hF
  have hg : Integrable (fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) ν.toMeasure := by
    refine .of_bound (hm.mono (projected_le u)).aestronglyMeasurable B (ae_of_all _ fun σ => ?_)
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hB)).trans_eq ?_
    rw [probReal_univ, mul_one]
  refine ae_eq_condExp_of_forall_setIntegral_eq (projected_le u) hi
    (fun s _ _ => hg.integrableOn) (fun s hs _ => ?_) hm.aestronglyMeasurable
  have hs' : MeasurableSet s := projected_le u s hs
  rw [← integral_indicator hs', ← integral_indicator hs', hν.integral_eq hβ u hu (hi.indicator hs')]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  obtain ⟨t, _, rfl⟩ := hs
  by_cases hσ : σ ∈ projection u ⁻¹' t
  · rw [Set.indicator_of_mem hσ]
    refine integral_congr_ae ((ae_projection u β e H σ).mono fun τ hτ => ?_)
    exact (Set.indicator_of_mem (show τ ∈ projection u ⁻¹' t by
      rw [Set.mem_preimage, hτ]; exact hσ) F).symm
  · rw [Set.indicator_of_notMem hσ]
    refine (integral_eq_zero_of_ae ((ae_projection u β e H σ).mono fun τ hτ => ?_)).symm
    exact Set.indicator_of_notMem (show τ ∉ projection u ⁻¹' t by
      rw [Set.mem_preimage, hτ]; exact hσ) F

theorem measurable_signs (u : Spin N) : Measurable (signs u) := by
  refine Measurable.of_eval fun x => ?_
  have h : MeasurableSet {σ : SpinConfiguration N | 0 ≤ height u (σ x)} :=
    (isClosed_le continuous_const ((continuous_height u).comp (continuous_apply x))).measurableSet
  refine measurable_to_bool ?_
  convert h using 1
  ext σ
  simp [signs]

/-- The heights along an axis almost surely do not vanish. -/
theorem ae_amplitude_pos (hβ : 0 ≤ β) (hH : 0 ≤ H) (hν : IsFieldGibbs β e H ν) (u : Spin N) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ x, 0 < amplitude u σ x := by
  refine ae_all_iff.mpr fun x => ?_
  obtain ⟨δ, hδ, hs⟩ := exists_sparse N hβ H
  have hz : ν.toMeasure.real {σ | amplitude u σ x ≤ 0} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
    have h := hs ν e u H hH le_rfl hν ε hε {x}
    rw [Finset.card_singleton, pow_one] at h
    rw [zero_add]
    refine (measureReal_mono (fun σ hσ => ?_) (measure_ne_top _ _)).trans h
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact lt_of_le_of_lt hσ (hδ ε hε)
  rw [ae_iff]
  simp only [not_lt]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz

/-- Conditional expectations of the signs at fixed projection. -/
theorem IsSelectedState.condExp_signs (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) {G : (Site → Bool) → ℝ} (hG : Measurable G) {B : ℝ}
    (hB : ∀ ω, |G ω| ≤ B) :
    (fun σ => ∫ ω, G ω ∂(law β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)).toMeasure)
      =ᵐ[ν.toMeasure] ν.toMeasure[fun σ => G (signs u σ) | projected u] := by
  have hm := hG.comp (measurable_signs u)
  refine Filter.EventuallyEq.trans ?_ (hν.condExp_eq hβ u hu hm fun σ => hB _)
  filter_upwards [ae_amplitude_pos hβ.le hν.strength hν.gibbs u] with σ hσ
  refine Eq.trans ?_ (integral_frozen_measurable u β e H σ hm).symm
  refine integral_congr_ae (ae_of_all _ fun ω => congrArg G (funext fun x => ?_))
  have h := height_paint u σ ω x
  rw [signs, h]
  cases hω : ω x with
  | true => simp [sign, (hσ x).le]
  | false => simp [sign, hσ x]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
