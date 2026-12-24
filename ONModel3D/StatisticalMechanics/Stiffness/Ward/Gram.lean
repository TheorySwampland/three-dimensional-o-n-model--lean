module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Form
import Mathlib.Data.Pi.Interval

/-! Reflection positivity makes the plane kernel positive definite. Every
probe reads finitely many spins of the closed half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The probe depends on finitely many spins of the closed half-space. -/
theorem probe_local (u : SpinSpace N) (r : ℝ) (x : Fin 2 → ℤ) :
    ∃ A : Set Site, A.Finite ∧ A ⊆ {x | 0 ≤ 2 * x 0} ∧ DependsOn (probe β T u r (lift x)) A := by
  refine ⟨Set.Icc (lift x - 1) (lift x + 1) ∩ {x | 0 ≤ 2 * x 0},
    (Set.finite_Icc _ _).inter_of_left _,Set.inter_subset_right,fun σ τ h => ?_⟩
  have h0 : lift x 0 = 0 := rfl
  have ha : σ (lift x) = τ (lift x) := h _ ⟨⟨by simp,by simp⟩,by simp [h0]⟩
  have hb (i : Fin 3) : σ (lift x + Pi.single i 1) = τ (lift x + Pi.single i 1) := by
    refine h _ ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
    · simp only [Pi.sub_apply,Pi.add_apply,Pi.one_apply,Pi.single_apply]
      split_ifs <;> omega
    · simp only [Pi.add_apply,Pi.one_apply,Pi.single_apply]
      split_ifs <;> omega
    · simp only [Set.mem_ofPred_eq,Pi.add_apply,Pi.single_apply,h0]
      split_ifs <;> omega
  have hc (i : Fin 2) : σ (lift x - Pi.single i.succ 1) = τ (lift x - Pi.single i.succ 1) := by
    refine h _ ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
    · simp only [Pi.sub_apply,Pi.one_apply,Pi.single_apply]
      split_ifs <;> omega
    · simp only [Pi.sub_apply,Pi.add_apply,Pi.one_apply,Pi.single_apply]
      split_ifs <;> omega
    · simp only [Set.mem_ofPred_eq,Pi.sub_apply,Pi.single_apply,h0,(Fin.succ_ne_zero i).symm,
        ite_false]
      omega
  have hd (i : Fin 2) : σ (lift x - Pi.single i.succ 1 + Pi.single i.succ 1) =
      τ (lift x - Pi.single i.succ 1 + Pi.single i.succ 1) := by
    rw [sub_add_cancel]
    exact ha
  simp only [probe,half,current,ha,hb,hc,hd]

theorem planeKernel_nonneg (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : IsGibbsState β ν) (hT : T.adjoint = -T) (u : SpinSpace N) (r : ℝ)
    (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * planeKernel β ν T u r (lift (x - y)) := by
  choose A hf hh hd using fun x => probe_local (β := β) (T := T) u r x
  let P (x : Fin 2 → ℤ) (σ : SpinConfiguration N) := probe β T u r (lift x) σ
  have hP (x) : Continuous (P x) := continuous_probe u r (lift x)
  have hm : Continuous fun σ : SpinConfiguration N => σ ∘ mirror :=
    continuous_pi fun z => continuous_apply (mirror z)
  let F (σ : SpinConfiguration N) := ∑ x ∈ s, c x * P x σ
  have hc : Continuous F := continuous_finsetSum _ fun x _ => continuous_const.mul (hP x)
  have hp := hr.axis 0 0 (⋃ x ∈ s, A x) (s.finite_toSet.biUnion fun x _ => hf x)
    (Set.iUnion₂_subset fun x _ => hh x) F
    ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ he =>
      Finset.sum_congr rfl fun x hx => congrArg (c x * ·)
        (hd x fun y hy => he y (Set.mem_biUnion (Finset.mem_coe.mpr hx) hy))⟩
  have hs (x y : Fin 2 → ℤ) :
      (∫ σ, P x σ * P y (σ ∘ mirror) ∂ν.toMeasure) = planeKernel β ν T u r (lift (y - x)) := by
    rw [← integral_probe hr hg hT,← integral_shift hr.stationary (lift x)
      (F := fun σ => probe β T u r (lift 0) σ * probe β T u r (lift (y - x)) (σ ∘ mirror))
      ((hP 0).mul ((hP (y - x)).comp hm))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have ha : (fun z => σ (lift x + z)) ∘ mirror = fun z => (σ ∘ mirror) (lift x + z) := by
      funext z
      simp only [Function.comp_apply,mirror_lift_add]
    simp only [P,ha,probe_shift,lift_zero,add_zero,lift_sub,add_sub_cancel]
  have he : (∫ σ, F σ * F (σ ∘ mirror) ∂ν.toMeasure) =
      ∑ x ∈ s, ∑ y ∈ s, c x * c y * planeKernel β ν T u r (lift (y - x)) := by
    have hq (σ : SpinConfiguration N) : F σ * F (σ ∘ mirror) =
        ∑ x ∈ s, ∑ y ∈ s, c x * c y * (P x σ * P y (σ ∘ mirror)) := by
      simp only [F,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have hi (x y : Fin 2 → ℤ) : Integrable
        (fun σ => c x * c y * (P x σ * P y (σ ∘ mirror))) ν.toMeasure :=
      (integrable_product (hP x) ((hP y).comp hm)).const_mul _
    simp only [hq]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul,hs]
  rw [Finset.sum_comm]
  refine (hp.trans_eq he).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm (c x)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
