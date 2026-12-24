module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Basic
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Bound
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Order.Compact

/-! Families of observables over all scales with bounded moments. They form an
algebra. Along an ultrafilter of large scales every such family has a limiting
mean, and families with vanishing mean square form an ideal in its kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (Scale)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A continuous observable at every scale. -/
abbrev Family (N : ℕ+) : Type := Scale → C(SpinConfiguration N, ℝ)

theorem integrable_map (A : C(SpinConfiguration N, ℝ)) : Integrable A ν.toMeasure :=
  Twist.integrable A.continuous

theorem integrable_pow (A : C(SpinConfiguration N, ℝ)) (n : ℕ) :
    Integrable (fun σ => A σ ^ n) ν.toMeasure :=
  Twist.integrable (A.continuous.pow n)

/-- Families whose even moments are bounded at all large scales. -/
def tempered (ν : ProbabilityMeasure (SpinConfiguration N)) : Subalgebra ℝ (Family N) where
  carrier := {A | ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ r in atTop, (∫ σ, A r σ ^ (2*n) ∂ν.toMeasure) ≤ C}
  mul_mem' {A B} hA hB n := by
    obtain ⟨C,hC⟩ := hA (2*n)
    obtain ⟨D,hD⟩ := hB (2*n)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC,hD] with r h1 h2
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← integral_add (integrable_pow (A r) _) (integrable_pow (B r) _)]
    refine integral_mono (integrable_pow ((A * B) r) _)
      ((integrable_pow (A r) _).add (integrable_pow (B r) _)) fun σ => ?_
    change (A r σ * B r σ) ^ (2*n) ≤ A r σ ^ (2*(2*n)) + B r σ ^ (2*(2*n))
    have h3 := two_mul_le_add_sq (A r σ ^ (2*n)) (B r σ ^ (2*n))
    have h4 : 0 ≤ A r σ ^ (2*n) := (even_two_mul n).pow_nonneg _
    have h5 : 0 ≤ B r σ ^ (2*n) := (even_two_mul n).pow_nonneg _
    rw [mul_pow, mul_comm 2 (2*n), pow_mul (A r σ) (2*n) 2, pow_mul (B r σ) (2*n) 2]
    nlinarith only [h3, mul_nonneg h4 h5]
  add_mem' {A B} hA hB n := by
    obtain ⟨C,hC⟩ := hA n
    obtain ⟨D,hD⟩ := hB n
    refine ⟨2^(2*n-1) * (C + D), ?_⟩
    filter_upwards [hC,hD] with r h1 h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
    rw [← integral_add (integrable_pow (A r) _) (integrable_pow (B r) _),
      ← integral_const_mul]
    refine integral_mono (integrable_pow ((A + B) r) _)
      (((integrable_pow (A r) _).add (integrable_pow (B r) _)).const_mul _) fun σ => ?_
    exact (even_two_mul n).add_pow_le
  algebraMap_mem' c n := by
    refine ⟨c^(2*n), .of_forall fun r => ?_⟩
    change (∫ _, c ^ (2*n) ∂ν.toMeasure) ≤ _
    simp

theorem mem_tempered {A : Family N} : A ∈ tempered ν ↔
    ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ r in atTop, (∫ σ, A r σ ^ (2*n) ∂ν.toMeasure) ≤ C := Iff.rfl

variable (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

include hU in
theorem exists_tendsto_mean (A : tempered ν) :
    ∃ l : ℝ, Tendsto (fun r => ∫ σ, A.val r σ ∂ν.toMeasure) U (𝓝 l) := by
  obtain ⟨C,hC⟩ := mem_tempered.mp A.property 1
  have h : ∀ᶠ r in (U : Filter Scale), (∫ σ, A.val r σ ∂ν.toMeasure) ∈ Set.Icc (-(1+C)) (1+C) := by
    filter_upwards [hU hC] with r hr
    rw [Set.mem_Icc, ← abs_le]
    have h1 : (∫ σ, (1 + A.val r σ ^ (2*1)) ∂ν.toMeasure) = 1 + ∫ σ, A.val r σ ^ (2*1) ∂ν.toMeasure := by
      rw [integral_add (integrable_const _) (integrable_pow (A.val r) _)]
      simp
    refine (abs_integral_le_integral_abs.trans ?_).trans (h1.trans_le (by linarith only [hr]))
    refine integral_mono (integrable_map (A.val r)).abs
      ((integrable_const _).add (integrable_pow (A.val r) _)) fun σ => ?_
    change |A.val r σ| ≤ 1 + A.val r σ ^ 2
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (A.val r σ - 1), sq_nonneg (A.val r σ + 1)]
  obtain ⟨l,_,hl⟩ := isCompact_Icc.ultrafilter_le_nhds
    (U.map fun r => ∫ σ, A.val r σ ∂ν.toMeasure) (le_principal_iff.mpr h)
  exact ⟨l,hl⟩

theorem tendsto_limUnder_mean (hU : (U : Filter Scale) ≤ atTop) (A : tempered ν) :
    Tendsto (fun r => ∫ σ, A.val r σ ∂ν.toMeasure) U
      (𝓝 (limUnder (U : Filter Scale) fun r => ∫ σ, A.val r σ ∂ν.toMeasure)) :=
  tendsto_nhds_limUnder (exists_tendsto_mean U hU A)

/-- The limiting mean along an ultrafilter. -/
def mean : tempered ν →ₗ[ℝ] ℝ where
  toFun A := limUnder (U : Filter Scale) fun r => ∫ σ, A.val r σ ∂ν.toMeasure
  map_add' A B := by
    refine tendsto_nhds_unique (tendsto_limUnder_mean U hU (A + B)) ?_
    refine ((tendsto_limUnder_mean U hU A).add (tendsto_limUnder_mean U hU B)).congr fun r => ?_
    exact (integral_add (integrable_map (A.val r)) (integrable_map (B.val r))).symm
  map_smul' c A := by
    refine tendsto_nhds_unique (tendsto_limUnder_mean U hU (c • A)) ?_
    refine ((tendsto_limUnder_mean U hU A).const_mul c).congr fun r => ?_
    exact (integral_const_mul c _).symm

theorem tendsto_mean (A : tempered ν) :
    Tendsto (fun r => ∫ σ, A.val r σ ∂ν.toMeasure) U (𝓝 (mean U hU A)) :=
  tendsto_limUnder_mean U hU A

theorem mean_eq {A : tempered ν} {l : ℝ}
    (h : Tendsto (fun r => ∫ σ, A.val r σ ∂ν.toMeasure) U (𝓝 l)) : mean U hU A = l :=
  tendsto_nhds_unique (tendsto_mean U hU A) h

theorem mean_one : mean U hU (1 : tempered ν) = 1 :=
  mean_eq U hU (tendsto_const_nhds.congr fun r => by
    change (1:ℝ) = ∫ _, (1:ℝ) ∂ν.toMeasure
    simp)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
