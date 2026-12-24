module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Mean

/-! Families with vanishing mean square form an ideal of the algebra of families
with bounded moments. The limiting mean does not see this ideal. Lattice maps which
preserve the law act on the algebra and keep the limiting mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (Scale)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean square tends to zero at large scales. -/
def IsNull (ν : ProbabilityMeasure (SpinConfiguration N)) (A : Family N) : Prop :=
  Tendsto (fun r => ∫ σ, A r σ ^ 2 ∂ν.toMeasure) atTop (𝓝 0)

theorem abs_integral_le (A B : C(SpinConfiguration N, ℝ)) : |∫ σ, A σ * B σ ∂ν.toMeasure| ≤
    Real.sqrt (∫ σ, A σ ^ 2 ∂ν.toMeasure) * Real.sqrt (∫ σ, B σ ^ 2 ∂ν.toMeasure) :=
  Twist.abs_integral_mul_le A.continuous B.continuous

theorem IsNull.tendsto_mul {A B : Family N} (hA : IsNull ν A) (hB : B ∈ tempered ν) :
    Tendsto (fun r => ∫ σ, A r σ * B r σ ∂ν.toMeasure) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := mem_tempered.mp hB 1
  have h := (hA.sqrt).mul_const (Real.sqrt C)
  rw [Real.sqrt_zero, zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hC] with r hr
  exact (abs_integral_le _ _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _))

/-- The ideal of families with vanishing mean square. -/
def nullIdeal (ν : ProbabilityMeasure (SpinConfiguration N)) : Ideal (tempered ν) where
  carrier := {A | IsNull ν A.val}
  zero_mem' := by
    refine tendsto_const_nhds.congr fun r => ?_
    change (0:ℝ) = ∫ _, (0:ℝ) ^ 2 ∂ν.toMeasure
    simp
  add_mem' {A B} hA hB := by
    have h := (Tendsto.add hA hB).const_mul 2
    rw [add_zero, mul_zero] at h
    refine squeeze_zero (fun r => integral_nonneg fun σ => sq_nonneg _) (fun r => ?_) h
    rw [← integral_add (integrable_pow (A.val r) 2) (integrable_pow (B.val r) 2), ← integral_const_mul]
    refine integral_mono (integrable_pow ((A + B).val r) 2)
      (((integrable_pow (A.val r) 2).add (integrable_pow (B.val r) 2)).const_mul 2) fun σ => ?_
    change (A.val r σ + B.val r σ) ^ 2 ≤ 2 * (A.val r σ ^ 2 + B.val r σ ^ 2)
    nlinarith only [sq_nonneg (A.val r σ - B.val r σ)]
  smul_mem' c A hA := by
    refine (IsNull.tendsto_mul hA (c * c * A).property).congr fun r => integral_congr_ae ?_
    refine .of_forall fun σ => ?_
    change A.val r σ * (c.val r σ * c.val r σ * A.val r σ) = (c.val r σ * A.val r σ) ^ 2
    ring

theorem mem_nullIdeal {A : tempered ν} : A ∈ nullIdeal ν ↔ IsNull ν A.val := Iff.rfl

theorem prod_sub_mem {ι : Type} (s : Finset ι) {A B : ι → tempered ν}
    (h : ∀ i ∈ s, A i - B i ∈ nullIdeal ν) : ∏ i ∈ s, A i - ∏ i ∈ s, B i ∈ nullIdeal ν := by
  rw [← Ideal.Quotient.eq, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i hi => Ideal.Quotient.eq.mpr (h i hi)

theorem mul_sub_mem {A B C D : tempered ν} (h : A - B ∈ nullIdeal ν) (h' : C - D ∈ nullIdeal ν) :
    A * C - B * D ∈ nullIdeal ν := by
  rw [← Ideal.Quotient.eq] at *
  rw [map_mul, map_mul, h, h']

variable (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

theorem mean_eq_of_null {A B : tempered ν} (h : A - B ∈ nullIdeal ν) :
    mean U hU A = mean U hU B := by
  rw [← sub_eq_zero, ← map_sub]
  refine mean_eq U hU ((IsNull.tendsto_mul h (1 : tempered ν).property).mono_left hU |>.congr fun r => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact mul_one _

/-- Compose every observable with a law-preserving map of the sites. -/
def pull (e : Scale → Site → Site)
    (he : ∀ r, MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e r) ν.toMeasure ν.toMeasure) :
    tempered ν →+* tempered ν where
  toFun A := ⟨fun r => (A.val r).comp ⟨fun σ => σ ∘ e r, by fun_prop⟩, fun n => by
    obtain ⟨C,hC⟩ := mem_tempered.mp A.property n
    refine ⟨C, hC.mono fun r hr => (le_of_eq ?_).trans hr⟩
    have h := integral_map (he r).aemeasurable
      ((A.val r).continuous.pow (2*n)).aestronglyMeasurable
    rw [(he r).map_eq] at h
    exact h.symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pull_apply (e : Scale → Site → Site)
    (he : ∀ r, MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e r) ν.toMeasure ν.toMeasure)
    (A : tempered ν) (r : Scale) (σ : SpinConfiguration N) :
    (pull e he A).val r σ = A.val r (σ ∘ e r) := rfl

theorem mean_pull (e : Scale → Site → Site)
    (he : ∀ r, MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e r) ν.toMeasure ν.toMeasure)
    (A : tempered ν) : mean U hU (pull e he A) = mean U hU A := by
  refine mean_eq U hU ((tendsto_mean U hU A).congr fun r => ?_)
  have h := integral_map (he r).aemeasurable (A.val r).continuous.aestronglyMeasurable
  rw [(he r).map_eq] at h
  exact h

theorem mean_sq_nonneg (A : tempered ν) : 0 ≤ mean U hU (A * A) :=
  ge_of_tendsto' (tendsto_mean U hU (A * A)) fun _ => integral_nonneg fun _ => mul_self_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
