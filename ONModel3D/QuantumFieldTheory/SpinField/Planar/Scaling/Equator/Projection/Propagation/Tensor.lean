module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.RealTime
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tensor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local tensor determination of joint distributions

A product of one-point cutoffs acts on the joint Schwartz space and
preserves the tensor form on the dense family of real generators.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation

open Critical QFTInfra.Foundation Metric
open Critical.Rotation (productTest productTest_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eq_of_eqOn_realTensors)
open scoped Topology

variable {n : ℕ} {U : Set (Point 2)}

theorem tensor_zero (v : Test 2 n →L[ℂ] ℂ) (hu : U ∈ 𝓝 0)
    (hv : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
      (∀ i, tsupport ⇑(f i) ⊆ U) → v (productTest f) = 0) :
    ∃ V ∈ 𝓝 (0 : Config 2 n), ∀ t : Test 2 n, tsupport ⇑t ⊆ V → v t = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let β : ContDiffBump (0 : Point 2) := ⟨r/4, r/2, by positivity, by linarith⟩
  let c : RealTest := β.hasCompactSupport.toSchwartzMap β.contDiff
  let X := productTest (fun _ : Fin n => c)
  let L : Test 2 n →L[ℂ] Test 2 n := SchwartzMap.smulLeftCLM ℂ ⇑X
  have hL (t : Test 2 n) (x) : L t x = X x * t x :=
    SchwartzMap.smulLeftCLM_apply_apply X.hasTemperateGrowth t x
  have hvL : v.comp L = 0 := by
    apply eq_of_eqOn_realTensors jointTensorDensity
    intro f t h
    let g := fun i => SchwartzMap.smulLeftCLM ℝ ⇑c (f i)
    have he (i) : ⇑(g i) = fun y => β y * f i y :=
      funext (SchwartzMap.smulLeftCLM_apply_apply c.hasTemperateGrowth (f i))
    have hc (i) : HasCompactSupport ⇑(g i) := by
      rw [he]
      exact β.hasCompactSupport.mul_right
    have hs (i) : tsupport ⇑(g i) ⊆ U := by
      rw [he]
      refine tsupport_mul_subset_left.trans ?_
      rw [β.tsupport_eq]
      exact (closedBall_subset_ball (half_lt_self hr)).trans hsub
    have ht : L t = productTest g := by
      refine SchwartzMap.ext fun x => ?_
      rw [hL, h x]
      simp only [X, productTest_apply, he, Finset.prod_mul_distrib, Complex.ofReal_mul]
      rfl
    change v (L t) = 0
    rw [ht]
    exact hv g hc hs
  refine ⟨ball 0 β.rIn, ball_mem_nhds _ β.rIn_pos, ?_⟩
  intro t ht
  have he : L t = t := by
    refine SchwartzMap.ext fun x => ?_
    rw [hL]
    by_cases hx : t x = 0
    · rw [hx, mul_zero]
    have hd := (dist_pi_lt_iff β.rIn_pos).mp (ht (subset_tsupport ⇑t hx))
    have hp (i) : c (x i) = 1 := β.one_of_mem_closedBall (hd i).le
    simp only [X, productTest_apply, hp, Finset.prod_const_one, Complex.ofReal_one, one_mul]
  exact (congrArg v he.symm).trans (DFunLike.congr_fun hvL t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation
end
