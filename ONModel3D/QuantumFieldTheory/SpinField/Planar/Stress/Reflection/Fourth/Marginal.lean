module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Restriction

/-! # Marginals of the two-color table in nested observation regions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open StatisticalMechanics.PhaseDiagram.XY.Current (internal_mono)

variable {A D : Finset Site}

def subtable (h : A ⊆ D) (τ : BondState D) : BondState A :=
  fun i e => τ i ⟨e.val, internal_mono h e.property⟩

theorem marginal_kernel (h : A ⊆ D) (ω : BondState A) (σ : SpinConfiguration 2) :
    (∑ τ : BondState D with subtable h τ = ω, kernel τ σ) = kernel ω σ := by
  let f : ↥(internalBonds A) → ↥(internalBonds D) :=
    fun e => ⟨e.val, internal_mono h e.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext
    (congrArg (fun e : ↥(internalBonds D) => e.val) he)
  let p (i : Fin 2) (e : ↥(internalBonds D)) (v : Bool) :=
    if v then opening i e.val σ else 1 - opening i e.val σ
  let q (i : Fin 2) (b : ↥(internalBonds D) → Bool) :=
    if b ∘ f = ω i then ∏ e, p i e (b e) else 0
  have hh (τ : BondState D) :
      (if subtable h τ = ω then kernel τ σ else 0) = ∏ i, q i (τ i) := by
    by_cases he : subtable h τ = ω
    · rw [ite_eq_left he]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (ite_eq_left (show τ i ∘ f = ω i from congrFun he i)).symm
    · rw [ite_eq_right he]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right (show τ i ∘ f ≠ ω i from hi))).symm
  rw [Finset.sum_filter]
  simp only [hh]
  have he : (∑ τ : BondState D, ∏ i, q i (τ i)) = ∏ i, ∑ b, q i b := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [he]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Tail.FK.restriction (p i) (fun _ => by simp [p]) f hf (ω i))
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases he : b ∘ f = ω i <;> simp [q, he]

theorem marginal_weight (h : A ⊆ D) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (ω : BondState A) :
    (∑ τ : BondState D with subtable h τ = ω, weight μ τ) = weight μ ω := by
  unfold weight
  rw [← integral_finsetSum _ (fun τ _ =>
    (continuous_kernel τ).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall (marginal_kernel h ω))

theorem marginal (h : A ⊆ D) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (p : BondState A → Prop) :
    (∑ ω : BondState A with p ω, weight μ ω) =
      ∑ τ : BondState D with p (fun i e => τ i ⟨e.val, internal_mono h e.property⟩),
        weight μ τ := by
  have hm (τ : BondState D) (hτ : τ ∈ Finset.univ.filter (fun τ => p (subtable h τ))) :
      subtable h τ ∈ Finset.univ.filter p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩
  change _ = ∑ τ : BondState D with p (subtable h τ), weight μ τ
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := subtable h) hm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← marginal_weight h μ ω]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun he => ⟨he.symm ▸ (Finset.mem_filter.mp hω).2, he⟩, And.right⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
