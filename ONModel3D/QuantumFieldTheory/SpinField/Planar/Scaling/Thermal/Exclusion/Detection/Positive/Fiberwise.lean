module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Partition
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Keep the intermediate collar as a direct integral. Contractivity
of the corrected operator holds fibre by fibre. The cost of the
replacement, on a specified vector, uses its own collar distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open FixedCenter.Large.Projection (lift)
open scoped InnerProductSpace

structure Fiberwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  op : Ω → E →L[ℝ] E
  measurable : AEStronglyMeasurable op μ
  bound : ∀ z, ‖op z‖ ≤ 1

namespace Fiberwise

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} (A : Fiberwise μ E)

theorem short (z : Ω) (x : E) : ‖A.op z x‖ ≤ ‖x‖ :=
  ((A.op z).le_of_opNorm_le (A.bound z) x).trans_eq (one_mul _)

theorem mem (x : Lp E 2 μ) : MemLp (fun z => A.op z (x z)) 2 μ := by
  have hc : Continuous (fun t : (E →L[ℝ] E) × E => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (Lp.memLp x).of_le (hc.comp_aestronglyMeasurable
    (A.measurable.prodMk (Lp.aestronglyMeasurable x))) (.of_forall fun z => A.short z _)

def image (x : Lp E 2 μ) : Lp E 2 μ := (A.mem x).toLp _

theorem image_ae (x : Lp E 2 μ) : ⇑(A.image x) =ᵐ[μ] (fun z => A.op z (x z)) :=
  (A.mem x).coeFn_toLp

theorem norm_image (x : Lp E 2 μ) : ‖A.image x‖ ≤ ‖x‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [A.image_ae x] with z hz
  rw [hz]
  exact A.short z _

def operator : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    ({toFun := A.image
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [A.image_ae (x+y),Lp.coeFn_add x y,
          Lp.coeFn_add (A.image x) (A.image y),A.image_ae x,A.image_ae y] with z h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,map_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [A.image_ae (c • x),Lp.coeFn_smul c x,
          Lp.coeFn_smul c (A.image x),A.image_ae x] with z h₁ h₂ h₃ h₄
        change A.image (c • x) z = (c • A.image x : Lp E 2 μ) z
        rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,map_smul]} :
        Lp E 2 μ →ₗ[ℝ] Lp E 2 μ) 1 fun x => by simpa using A.norm_image x

theorem operator_ae (x : Lp E 2 μ) :
    ⇑(A.operator x) =ᵐ[μ] (fun z => A.op z (x z)) := A.image_ae x

theorem norm_operator : ‖A.operator‖ ≤ 1 :=
  A.operator.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact A.norm_image x

theorem error (B : Fiberwise μ E) (x : Lp E 2 μ) :
    ‖A.operator x - B.operator x‖^2 = ∫ z, ‖(A.op z - B.op z) (x z)‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [A.operator_ae x,B.operator_ae x,Lp.coeFn_sub (A.operator x) (B.operator x)]
    with z ha hb he
  rw [he,Pi.sub_apply,ha,hb,real_inner_self_eq_norm_sq]
  rfl

variable [CompleteSpace E]

def dual : Fiberwise μ E where
  op z := adjoint (A.op z)
  measurable := adjoint.continuous.comp_aestronglyMeasurable A.measurable
  bound z := by rw [LinearIsometryEquiv.norm_map]; exact A.bound z

theorem dual_operator : A.dual.operator = adjoint A.operator := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [A.dual.operator_ae x,A.operator_ae y] with z h g
  rw [h,g]
  exact adjoint_inner_left _ _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def pull (U : H →ₗᵢ[ℝ] Lp E 2 μ) : H →L[ℝ] H :=
  (adjoint U.toContinuousLinearMap).comp (A.operator.comp U.toContinuousLinearMap)

omit [CompleteSpace E] [CompleteSpace H] in
theorem norm_isometry (U : H →ₗᵢ[ℝ] Lp E 2 μ) : ‖U.toContinuousLinearMap‖ ≤ 1 :=
  U.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact (U.norm_map x).le

theorem norm_pull (U : H →ₗᵢ[ℝ] Lp E 2 μ) : ‖A.pull U‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_isometry U)).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) A.norm_operator).trans (norm_isometry U))

theorem dual_pull (U : H →ₗᵢ[ℝ] Lp E 2 μ) :
    A.dual.pull U = adjoint (A.pull U) := by
  simp only [pull,dual_operator,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem pull_error (B : Fiberwise μ E) (U : H →ₗᵢ[ℝ] Lp E 2 μ) (x : H) :
    ‖A.pull U x - B.pull U x‖^2 ≤ ∫ z, ‖(A.op z - B.op z) (U x z)‖^2 ∂μ := by
  rw [← A.error B]
  let D := adjoint U.toContinuousLinearMap
  have hd : ‖D‖ ≤ 1 := by unfold D; rw [LinearIsometryEquiv.norm_map]; exact norm_isometry U
  change ‖D (A.operator (U x)) - D (B.operator (U x))‖ ^ 2 ≤ _
  rw [← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((D.le_of_opNorm_le hd _).trans_eq (one_mul _)) _

theorem pull_positive {I : Type} [Fintype I] (U : Plane I →ₗᵢ[ℝ] Lp E 2 μ)
    (h : ∀ f g : Test I, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∀ᵐ z ∂μ, 0 ≤ ⟪U (lift f) z,A.op z (U (lift g) z)⟫_ℝ) :
    Preserves (A.pull U) := by
  intro f g hf hg
  change 0 ≤ ⟪lift f,adjoint U.toContinuousLinearMap (A.operator (U (lift g)))⟫_ℝ
  rw [adjoint_inner_right,L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h f g hf hg,A.operator_ae (U (lift g))] with z hz he
  rw [he]
  exact hz

end Fiberwise
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
