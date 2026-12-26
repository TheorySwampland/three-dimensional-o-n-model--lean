module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Definition
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Prod

/-! Marginal identities and cyclic monotonicity on the support of a plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {X Y : Type*}

/-- Cyclic monotonicity, allowing repeated points in the support. -/
def Cyclic (C : X × Y → ℝ) (S : Set (X × Y)) : Prop :=
  ∀ n : ℕ, ∀ z : Fin n → X × Y, (∀ i, z i ∈ S) → ∀ σ : Equiv.Perm (Fin n),
    (∑ i, C (z i)) ≤ ∑ i, C ((z (σ i)).1, (z i).2)

variable [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}

namespace IsPlan

theorem probability [IsProbabilityMeasure μ] (h : IsPlan μ ν π) : IsProbabilityMeasure π := by
  constructor
  rw [← Set.preimage_univ (f := @Prod.fst X Y), ← Measure.map_apply measurable_fst
    MeasurableSet.univ, h.fst, measure_univ]

theorem prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsPlan μ ν (μ.prod ν) :=
  ⟨by simp, by simp⟩

theorem ae_fst (h : IsPlan μ ν π) {P : X → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂π, P z.1 := by
  rw [← h.fst] at hp
  exact ae_of_ae_map measurable_fst.aemeasurable hp

theorem ae_snd (h : IsPlan μ ν π) {P : Y → Prop} (hp : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ z ∂π, P z.2 := by
  rw [← h.snd] at hp
  exact ae_of_ae_map measurable_snd.aemeasurable hp

theorem ae_prod (h : IsPlan μ ν π) {K : Set X} {L : Set Y}
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ L) : ∀ᵐ z ∂π, z ∈ K ×ˢ L :=
  (h.ae_fst hμ).and (h.ae_snd hν)

theorem integral_fst (h : IsPlan μ ν π) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    (∫ z, f z.1 ∂π) = ∫ x, f x ∂μ := by
  rw [← h.fst] at hf ⊢
  exact (integral_map measurable_fst.aemeasurable hf).symm

theorem integral_snd (h : IsPlan μ ν π) {f : Y → ℝ} (hf : AEStronglyMeasurable f ν) :
    (∫ z, f z.2 ∂π) = ∫ y, f y ∂ν := by
  rw [← h.snd] at hf ⊢
  exact (integral_map measurable_snd.aemeasurable hf).symm

theorem integrable_fst (h : IsPlan μ ν π) {E : Type*} [NormedAddCommGroup E]
    {f : X → E} (hf : Integrable f μ) : Integrable (fun z => f z.1) π := by
  rw [← h.fst] at hf
  exact hf.comp_measurable measurable_fst

theorem integrable_snd (h : IsPlan μ ν π) {E : Type*} [NormedAddCommGroup E]
    {f : Y → E} (hf : Integrable f ν) : Integrable (fun z => f z.2) π := by
  rw [← h.snd] at hf
  exact hf.comp_measurable measurable_snd

end IsPlan

namespace HasDensity

variable {ι : Type*} [Fintype ι]
variable {K : Set (ι → ℝ)} {p : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)}

theorem absolutelyContinuous_restrict (h : HasDensity K p μ) : μ ≪ volume.restrict K := by
  rw [h.eq]
  exact withDensity_absolutelyContinuous _ _

theorem absolutelyContinuous (h : HasDensity K p μ) : μ ≪ volume :=
  h.absolutelyContinuous_restrict.trans Measure.restrict_le_self.absolutelyContinuous

theorem ae_mem (h : HasDensity K p μ) (hK : MeasurableSet K) : ∀ᵐ x ∂μ, x ∈ K :=
  h.absolutelyContinuous_restrict.ae_le (ae_restrict_mem hK)

end HasDensity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
