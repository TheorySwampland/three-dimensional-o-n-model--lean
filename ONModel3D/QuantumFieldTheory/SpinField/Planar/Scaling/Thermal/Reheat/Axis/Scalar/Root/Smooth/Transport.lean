module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Rule
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Transport
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transfer of continuous differentiability under translations, changes of
the magnetic unit and orthogonal changes of frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter Matrix QFTInfra.Foundation
open scoped Topology

variable {F G : Entries} {n : ℕ} {x : Point 2} {y : Config 2 n} {Q : FieldLaw 2}
  {r : ℝ} {i j : Fin 3} {l : Fin n → Fin 2}

theorem of_translation (ht : Sphere.Translates (fun n l y x => F n l y i j x))
    (hi : Function.Injective (Fin.cons x y)) (u : Point 2)
    (hd : ContDiffAt ℝ 1 (F n l (fun k => y k + u) i j) (x+u)) :
    ContDiffAt ℝ 1 (F n l y i j) x := by
  have hc : ContDiffAt ℝ 1 (fun z => z+u) x := by fun_prop
  refine (hd.comp x hc).congr_of_eventuallyEq ?_
  filter_upwards [Curl.separated_eventually hi] with z hz
  exact (ht l y z hz u).symm

theorem of_dilation (hf : Sphere.Follows Q (fun n l y x => F n l y i j x)
    (fun n l y x => G n l y i j x) r) (hr : 0 < r) (hp : 0 < profile Q r)
    (hi : Function.Injective (Fin.cons x y))
    (hd : ContDiffAt ℝ 1 (G n l (r⁻¹ • y) i j) (r⁻¹ • x)) :
    ContDiffAt ℝ 1 (F n l y i j) x := by
  let c := r^3 * (Real.sqrt (profile Q r))⁻¹ ^ n
  have hc : 0 < c := by unfold c; positivity
  have hu : ContDiffAt ℝ 1 (fun z : Point 2 => r⁻¹ • z) x := by fun_prop
  refine ((contDiffAt_const (c := c⁻¹)).mul (hd.comp x hu)).congr_of_eventuallyEq ?_
  filter_upwards [Curl.separated_eventually hi] with z hz
  have hi' : Function.Injective (Fin.cons (r⁻¹ • z) (r⁻¹ • y)) := by
    have h := (smul_right_injective (Point 2) (inv_ne_zero hr.ne')).comp hz
    rwa [Fin.comp_cons] at h
  have he : G n l (r⁻¹ • y) i j (r⁻¹ • z) = c * F n l y i j z := by
    simpa only [smul_inv_smul₀ hr.ne'] using hf l _ _ hi'
  exact (congrArg (c⁻¹ * ·) he).trans (inv_mul_cancel_left₀ hc.ne' _) |>.symm

theorem of_rotation (ht : Curl.TensorLaw F) (hi : Function.Injective (Fin.cons x y))
    {O : Stress.Tensor} (hO : O.transpose * O = 1)
    (hd : ∀ i j, ContDiffAt ℝ 1 (F n l (O.mulVec ∘ y) i j) (O *ᵥ x)) (i j : Fin 3) :
    ContDiffAt ℝ 1 (F n l y i j) x := by
  have hL : ContDiffAt ℝ 1 O.mulVec x := O.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt
  have he (z : Point 2) : O.transpose *ᵥ (O *ᵥ z) = z := by
    rw [mulVec_mulVec,hO,one_mulVec]
  have ho : Function.Injective O.mulVec := Function.LeftInverse.injective he
  have hh : F n l y i j =ᶠ[𝓝 x] fun z =>
      ∑ a, ∑ b, O.transpose i a * O.transpose j b * F n l (O.mulVec ∘ y) a b (O *ᵥ z) := by
    filter_upwards [Curl.separated_eventually hi] with z hz
    have hi' := ho.comp hz
    rw [Fin.comp_cons] at hi'
    have h₁ := ht.turns l _ _ hi' O.transpose
      (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hO) i j
    have hy : O.transpose.mulVec ∘ (O.mulVec ∘ y) = y := funext fun k => he _
    rwa [hy,he] at h₁
  exact (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    contDiffAt_const.mul ((hd a b).comp x hL)).congr_of_eventuallyEq hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
