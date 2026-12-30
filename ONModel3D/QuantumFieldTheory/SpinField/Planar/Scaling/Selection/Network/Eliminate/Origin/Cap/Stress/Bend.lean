module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The action of a special conformal velocity on one mark is the inverted
picture of a translation of that mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical MeasureTheory Filter QFTInfra.CFT QFTInfra.Foundation Matrix
open Critical.Interaction (Kernel)
open Stress hiding reflection
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Geometry (radius_pos radius_sq)
open scoped Topology ContDiff

variable {K : Kernel 2} {Δ : ℝ} {n : ℕ}

/-- A kernel of scalars of dimension `Δ` and its two basic symmetries. -/
structure Scalar (K : Kernel 2) (Δ : ℝ) : Prop where
  smooth : ∀ {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n}, Function.Injective y → ContDiffAt ℝ ∞ (K n l) y
  shift : ∀ {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n}, Function.Injective y → ∀ c : Point 2,
    K n l (fun i => y i + c) = K n l y
  invert : ∀ {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n}, Function.Injective y → (∀ i, y i ≠ 0) →
    K n l (inversion ∘ y) = (∏ i, radius (y i) ^ (2*Δ)) * K n l y

theorem scalar_of_conformal {H : ScalarStressKernel 2 (Fin 2)} (hH : H.IsConformal (fun _ => Δ))
    (hm : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z → H m (.inl ∘ l) z = K m l z) :
    Scalar K Δ := by
  refine ⟨fun {n} l y hy => ?_,fun {n} l y hy c => ?_,fun {n} l y hy h₀ => ?_⟩
  · have ho : IsOpen {z : Config 2 n | Function.Injective z} :=
      Fixed.Construction.isOpen_injective_config n
    refine ((hH.smooth n (.inl ∘ l)).contDiffAt (ho.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hy] with z hz
    exact (hm n l z hz).symm
  · have h := (hH.primary n (.inl ∘ l) y hy).1 1 c 1 (by simp) one_pos
    have h₁ : (fun i => (1:ℝ) • (1 : Tensor).mulVec (y i) + c) = fun i => y i + c := by
      simp only [one_mulVec,one_smul]
    have h₂ : ScalarStressKernel.transform (1 : Tensor) ∘ (.inl ∘ l : Fin n → Fin 2 ⊕ Tensor) = .inl ∘ l := rfl
    rw [h₁,h₂,Real.one_rpow,one_mul] at h
    rw [← hm n l _ fun i j hij => hy (add_right_cancel hij),← hm n l y hy]
    exact h
  · have h := (hH.primary n (.inl ∘ l) y hy).2 h₀
    have hi : Function.Injective (inversion ∘ y) := UniqueCFT.Kelvin.inv_bijective.1.comp hy
    rw [← hm n l _ hi,← hm n l y hy]
    exact h

theorem bent_smooth (a : Fin 3) : ContDiff ℝ ∞ (bent a) := (special_smooth a).neg

theorem jac_bent (a : Fin 3) (x : Point 2) : (∑ b, jac (bent a) x b b) = -(6 * x a) := by
  have h (b : Fin 3) : jac (bent a) x b b = -jac (fun z => specialField z a) x b b := by
    have := fderiv_fun_neg (𝕜 := ℝ) (f := fun z => specialField z a b) (x := x)
    exact congrArg (· (axis b)) this
  simp only [h,Finset.sum_neg_distrib,jac_special,specialFrame,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,Fin.sum_univ_three]
  simp only [ite_true]
  ring

private theorem weight_line (Δ : ℝ) {x : Point 2} (hx : x ≠ 0) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => radius (x + t • bent a x) ^ (2*Δ)) (-(2 * Δ * x a) * radius x ^ (2*Δ)) 0 := by
  have hr := radius_pos hx
  have hp (z : Point 2) : radius z ^ (2*Δ) = (radius z ^ 2) ^ Δ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (show 0 ≤ radius z from Real.sqrt_nonneg _)]
    norm_num
  have h₁ : HasDerivAt (fun t : ℝ => ∑ i, (x i + t * bent a x i) * (x i + t * bent a x i))
      (∑ i, (bent a x i * x i + x i * bent a x i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h : HasDerivAt (fun t : ℝ => x i + t * bent a x i) (bent a x i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (bent a x i)).const_add (x i)
    refine (h.fun_mul h).congr_deriv ?_
    simp only [zero_mul,add_zero]
  have h₂ (t : ℝ) : radius (x + t • bent a x) ^ 2 = ∑ i, (x i + t * bent a x i) * (x i + t * bent a x i) :=
    radius_sq _
  have h₃ : (∑ i, (x i + 0 * bent a x i) * (x i + 0 * bent a x i)) = radius x ^ 2 := by
    rw [radius_sq]
    simp only [zero_mul,add_zero]
    rfl
  have h₄ := h₁.rpow_const (p := Δ) (Or.inl (by rw [h₃]; positivity))
  have h₅ : (∑ i, (bent a x i * x i + x i * bent a x i)) = -(2 * x a * radius x ^ 2) := by
    have h₆ : (∑ i, x i * bent a x i) = -(x a * radius x ^ 2) := by
      have h₇ : x ⬝ᵥ axis a = x a := by simp [axis,dotProduct,Pi.single_apply]
      change x ⬝ᵥ bent a x = _
      rw [bent,specialField,dotProduct_neg,dotProduct_sub,dotProduct_smul,dotProduct_smul,← radius_sq,h₇,
        smul_eq_mul,smul_eq_mul]
      ring
    rw [Finset.sum_add_distrib]
    simp only [mul_comm (bent a x _)]
    rw [h₆]
    ring
  rw [h₃,h₅] at h₄
  refine (h₄.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · dsimp only
    rw [hp,h₂]
  rw [hp,Real.rpow_sub_one (by positivity)]
  field_simp

/-- The translation of a mark in the inverted picture. -/
theorem action_inversion (hK : Scalar K Δ) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) (h₀ : ∀ i, y i ≠ 0) (i : Fin n) (a : Fin 3) :
    fderiv ℝ (K n l) (inversion ∘ y) (Pi.single i (axis a)) =
      (∏ j, radius (y j) ^ (2*Δ)) * localAction Δ (K n l) y (bent a) i := by
  let w : Config 2 n := Pi.single i (bent a (y i))
  let c (t : ℝ) : Config 2 n := y + t • w
  have hc₀ : c 0 = y := by simp [c]
  have hc : HasDerivAt c w 0 := by
    simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
  have hinj : Function.Injective (inversion ∘ y) := UniqueCFT.Kelvin.inv_bijective.1.comp hy
  have ho : IsOpen {z : Config 2 n | Function.Injective z} := Fixed.Construction.isOpen_injective_config n
  have hn : IsOpen {z : Config 2 n | ∀ j, z j ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_apply j) continuous_const
  -- the inverted curve
  have h₁ : HasDerivAt (fun t => inversion ∘ c t) (Pi.single i (axis a) : Config 2 n) 0 := by
    refine hasDerivAt_pi.mpr fun j => ?_
    have hd : HasFDerivAt inversion (fderiv ℝ inversion (c 0 j)) (c 0 j) := by
      rw [hc₀]
      exact (UniqueCFT.Kelvin.hasFDerivAt_inv (h₀ j)).differentiableAt.hasFDerivAt
    refine (hd.comp_hasDerivAt 0 (hasDerivAt_pi.mp hc j)).congr_deriv ?_
    rw [hc₀]
    by_cases hj : j = i
    · subst hj
      simp only [w,Pi.single_eq_same]
      exact inversion_bent (h₀ j) a
    simp only [w,Pi.single_eq_of_ne hj,map_zero]
  have h₂ : HasDerivAt (fun t => K n l (inversion ∘ c t))
      (fderiv ℝ (K n l) (inversion ∘ y) (Pi.single i (axis a))) 0 := by
    have hd : HasFDerivAt (K n l) (fderiv ℝ (K n l) (inversion ∘ y)) (inversion ∘ c 0) := by
      rw [hc₀]
      exact ((hK.smooth l hinj).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 h₁
  -- the factor
  have h₃ : HasDerivAt (fun t => ∏ j, radius (c t j) ^ (2*Δ))
      (-(2 * Δ * y i a) * ∏ j, radius (y j) ^ (2*Δ)) 0 := by
    have he (t : ℝ) : (∏ j, radius (c t j) ^ (2*Δ)) =
        radius (y i + t • bent a (y i)) ^ (2*Δ) * ∏ j ∈ Finset.univ.erase i, radius (y j) ^ (2*Δ) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj => ?_)
      · simp only [c,w,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same]
      simp only [c,w,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1,smul_zero,add_zero]
    refine (((weight_line Δ (h₀ i) a).mul_const _).congr_of_eventuallyEq (.of_forall he)).congr_deriv ?_
    rw [mul_assoc,Finset.mul_prod_erase _ (fun j => radius (y j) ^ (2*Δ)) (Finset.mem_univ i)]
  have h₄ : HasDerivAt (fun t => K n l (c t)) (fderiv ℝ (K n l) y w) 0 := by
    have hd : HasFDerivAt (K n l) (fderiv ℝ (K n l) y) (c 0) := by
      rw [hc₀]
      exact ((hK.smooth l hy).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hc
  have h₅ := h₃.mul h₄
  have h₆ : (fun t => K n l (inversion ∘ c t)) =ᶠ[𝓝 0] fun t => (∏ j, radius (c t j) ^ (2*Δ)) * K n l (c t) := by
    have hm : ∀ᶠ z in 𝓝 (c 0), Function.Injective z ∧ ∀ j, z j ≠ 0 := by
      rw [hc₀]
      exact (ho.eventually_mem hy).and (hn.eventually_mem h₀)
    filter_upwards [hc.continuousAt.eventually hm] with t ht
    exact hK.invert l ht.1 ht.2
  rw [h₂.unique (h₅.congr_of_eventuallyEq h₆),hc₀,localAction,jac_bent]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
