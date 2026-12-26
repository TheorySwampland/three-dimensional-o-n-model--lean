module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Area
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Support
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The pointwise Jacobian identity on the source of an injective transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {K S : Set (ι → ℝ)} {p q J : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)} {T : (ι → ℝ) → ι → ℝ}
local notation "E" => (ι → ℝ)

theorem HasDensity.real (hp : HasDensity K p μ) (hS : MeasurableSet S) (hs : S ⊆ K) :
    μ.real S = ∫ x in S, p x := by
  rw [measureReal_def, hp.eq, withDensity_apply _ hS, Measure.restrict_restrict hS,
    inter_eq_self_of_subset_left hs, integral_eq_lintegral_of_nonneg_ae]
  · filter_upwards [ae_restrict_mem hS] with x hx
    exact (hp.pos x (hs hx)).le
  · exact (hp.continuousOn.mono hs).aestronglyMeasurable hS

theorem HasDensity.integral_one [IsProbabilityMeasure μ] (hp : HasDensity K p μ)
    (hS : MeasurableSet S) (hs : S ⊆ K) (ha : ∀ᵐ x ∂μ, x ∈ S) :
    (∫ x in S, p x) = 1 := by
  rw [← hp.real hS hs, measureReal_def, (prob_compl_eq_zero_iff hS).mp ha, ENNReal.toReal_one]

theorem HasDensity.restrict_ac (hp : HasDensity K p μ) (hS : ∀ᵐ x ∂μ, x ∈ S) :
    μ ≪ volume.restrict S := by
  have h : μ.restrict S ≪ volume.restrict S := hp.absolutelyContinuous.restrict _
  rwa [Measure.restrict_eq_self_of_ae_mem hS] at h

theorem Area.mass (h : Area S T J) (hp : HasDensity K p μ) (hK : IsCompact K)
    (ht : MapsTo T S K) :
    IntegrableOn (fun x => |J x| * p (T x)) S ∧
    (∫ x in S, |J x| * p (T x)) = μ.real (T '' S) := by
  rw [hp.real h.image ht.image_subset]
  exact h.change p ((hp.continuousOn.integrableOn_compact hK).mono_set ht.image_subset)

theorem Area.mass_le [IsProbabilityMeasure μ] (h : Area S T J) (hp : HasDensity K p μ)
    (hK : IsCompact K) (ht : MapsTo T S K) :
    (∫ x in S, |J x| * p (T x)) ≤ 1 :=
  (h.mass hp hK ht).2.le.trans measureReal_le_one

theorem jacobian_eq [DecidableEq ι] (hp : HasDensity K p μ) (hq : HasDensity K q ν)
    (hK : IsCompact K) (hS : MeasurableSet S) (hs : S ⊆ K) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (hm : Measurable T) (ht : MapsTo T S K) (hi : InjOn T S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ T x) (hmap : μ.map T = ν) :
    ∀ᵐ x ∂volume.restrict S, p x = |(jac T x).det| * q (T x) := by
  have harea {A : Set E} (hmA : MeasurableSet A) (hA : A ⊆ S) :
      Area A T (fun x => (jac T x).det) :=
    area_of_deriv hmA (hi.mono hA) fun x hx => (hasFDerivAt_jac (hd x (hA hx))).hasFDerivWithinAt
  have hq' := ((harea hS Subset.rfl).mass hq hK ht).1
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((hp.continuousOn.integrableOn_compact hK).mono_set hs) hq' ?_
  intro A hA _
  rw [Measure.restrict_restrict hA]
  have hAS := hA.inter hS
  have h' := harea hAS inter_subset_right
  have hB := h'.image
  rw [← hp.real hAS (inter_subset_right.trans hs), (h'.mass hq hK
    (ht.mono_left inter_subset_right)).2, ← hmap, measureReal_def, measureReal_def,
    Measure.map_apply hm hB]
  have e : μ (T ⁻¹' (T '' (A ∩ S))) = μ (A ∩ S) := by
    calc
      _ = μ.restrict S (T ⁻¹' (T '' (A ∩ S))) := by rw [Measure.restrict_eq_self_of_ae_mem ha]
      _ = _ := by rw [Measure.restrict_apply (hm hB), hi.preimage_image_inter inter_subset_right]
  rw [e]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
