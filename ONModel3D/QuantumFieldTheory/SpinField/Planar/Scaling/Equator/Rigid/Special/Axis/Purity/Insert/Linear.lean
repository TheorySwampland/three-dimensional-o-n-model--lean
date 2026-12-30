module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Observe
import Mathlib.Tactic.Ring

/-! The operator of a reading between two planes is linear in the reading.
The lattice limit preserves scalar multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Stress.Fixed (IsBoundedObservable Observable)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

variable {F G : Observable} (hF : IsBoundedObservable F) (hG : IsBoundedObservable G) (a b : ℕ)

include hν hF in
private theorem sandwich_integrable (x y : Whole ν) :
    Integrable (fun σ => conj (x.val σ) * ((F (shift (lift a) σ) : ℂ) *
      y.val (shift (lift (a+b)) σ))) ν.toMeasure := by
  have hs := Scaling.Thermal.Bond.shift_preserves hν (lift (a+b))
  have hxy : Integrable (fun σ => ‖x.val σ‖ * ‖y.val (shift (lift (a+b)) σ)‖) ν.toMeasure :=
    MemLp.integrable_mul (Lp.memLp x.val).norm ((Lp.memLp y.val).comp_measurePreserving hs).norm
  refine (hxy.const_mul (scale hF)).mono' ?_ (.of_forall fun σ => ?_)
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x.val)).mul
      ((Complex.measurable_ofReal.comp (measurable_lift hF a)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable y.val).comp_measurePreserving hs))
  · rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (le_scale hF _) (by positivity)

theorem sandwich_congr (h : F = G) : sandwich hν hF a b = sandwich hν hG a b := by
  subst G
  rfl

theorem sandwich_add : sandwich hν (hF.add hG) a b = sandwich hν hF a b + sandwich hν hG a b := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [add_apply,inner_add_right,sandwich_inner,sandwich_inner,sandwich_inner,
    ← integral_add (sandwich_integrable hν hF a b x y) (sandwich_integrable hν hG a b x y)]
  exact integral_congr_ae (.of_forall fun σ => by
    dsimp only
    rw [Pi.add_apply,Complex.ofReal_add,add_mul,mul_add])

theorem sandwich_sub : sandwich hν (hF.sub hG) a b = sandwich hν hF a b - sandwich hν hG a b := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [sub_apply,inner_sub_right,sandwich_inner,sandwich_inner,sandwich_inner,
    ← integral_sub (sandwich_integrable hν hF a b x y) (sandwich_integrable hν hG a b x y)]
  exact integral_congr_ae (.of_forall fun σ => by
    dsimp only
    rw [Pi.sub_apply,Complex.ofReal_sub,sub_mul,mul_sub])

theorem sandwich_smul (z : ℝ) : sandwich hν (hF.smul z) a b = (z:ℂ) • sandwich hν hF a b := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [smul_apply,inner_smul_right,sandwich_inner,sandwich_inner,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => by
    dsimp only
    rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    ring)

variable {S T : ℕ → Whole ν →L[ℂ] Whole ν}

theorem limit_add (hS : Tame U S) (hT : Tame U T) :
    physicalLimit hν hW ht (fun i => S i + T i) =
      physicalLimit hν hW ht S + physicalLimit hν hW ht T := by
  have hp : Tame U fun i => S i + T i := by
    obtain ⟨C,hC⟩ := hS
    obtain ⟨D,hD⟩ := hT
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD] with i h₁ h₂
    exact (norm_add_le (S i) (T i)).trans (add_le_add h₁ h₂)
  refine limit_unique hν hW ht hp fun x y ξ η hx hy => ?_
  rw [add_apply,inner_add_right]
  refine ((limit_inner hν hW ht hS hx hy).add (limit_inner hν hW ht hT hx hy)).congr fun i => ?_
  rw [add_apply,inner_add_right]

theorem limit_smul (hS : Tame U S) (z : ℂ) :
    physicalLimit hν hW ht (fun i => z • S i) = z • physicalLimit hν hW ht S := by
  have hp : Tame U fun i => z • S i := by
    obtain ⟨C,hC⟩ := hS
    refine ⟨‖z‖*C,?_⟩
    filter_upwards [hC] with i hi
    have hC' := (norm_nonneg (S i)).trans hi
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg z) hC') fun x => ?_
    rw [smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((S i).le_of_opNorm_le hi x) (norm_nonneg z)
  refine limit_unique hν hW ht hp fun x y ξ η hx hy => ?_
  rw [smul_apply,inner_smul_right]
  refine ((limit_inner hν hW ht hS hx hy).const_mul z).congr fun i => ?_
  rw [smul_apply,inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
