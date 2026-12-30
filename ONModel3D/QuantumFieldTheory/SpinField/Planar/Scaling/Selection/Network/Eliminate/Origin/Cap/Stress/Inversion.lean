module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law
public import UniqueCFT.Conformal.Kelvin.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Inversion exchanges constant velocities and special conformal
velocities. The charge of a stress kernel and the action on the marks change
by the same factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical MeasureTheory Filter QFTInfra.CFT QFTInfra.Foundation Matrix
open Critical.Interaction (Kernel)
open Stress hiding reflection
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Geometry (radius_pos radius_sq reflection_apply reflection_symm reflection_orthogonal)
open scoped Topology ContDiff

variable {G H : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ} {x : Point 2}

private theorem same (x : Point 2) : reflection x = Stress.reflection x := by
  rw [Stress.reflection,Stress.Geometry.interaction_radius]
  rfl

private theorem frame_apply (y v : Point 2) :
    reflection y *ᵥ v = v - ((2 / radius y ^ 2) * (y ⬝ᵥ v)) • y := by rw [same,reflection_apply]

private theorem frame_symm (y : Point 2) : (reflection y).transpose = reflection y := by
  rw [same,reflection_symm]

/-- The image of a constant velocity under inversion. -/
def bent (a : Fin 3) (x : Point 2) : Point 2 := -specialField x a

theorem bent_eq (hx : x ≠ 0) (a : Fin 3) :
    bent a x = radius x ^ 2 • (reflection x *ᵥ axis a) := by
  have hr := (radius_pos hx).ne'
  have h : x ⬝ᵥ axis a = x a := by simp [axis,dotProduct,Pi.single_apply]
  have h₁ : radius x ^ 2 * (2 / radius x ^ 2 * x a) = 2 * x a := by field_simp
  rw [bent,specialField,frame_apply,h,smul_sub,smul_smul,h₁,neg_sub]

theorem inversion_fderiv (hx : x ≠ 0) (v : Point 2) :
    fderiv ℝ inversion x v = (radius x ^ 2)⁻¹ • (reflection x *ᵥ v) := by
  have hr := (radius_pos hx).ne'
  have h₁ : HasFDerivAt (fun y : Point 2 => ∑ i, y i * y i)
      (∑ i, (x i • ContinuousLinearMap.proj i + x i • ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).mul (hasFDerivAt_apply i x)
  have he (y : Point 2) : radius y ^ 2 = ∑ i, y i * y i := radius_sq y
  have hn : (∑ i, x i * x i) ≠ 0 := by rw [← he]; exact pow_ne_zero 2 hr
  have h₂ := ((hasDerivAt_inv hn).comp_hasFDerivAt x h₁).smul (hasFDerivAt_id x)
  have h₃ : (inversion : Point 2 → Point 2) = fun y => (∑ i, y i * y i)⁻¹ • y :=
    funext fun y => by rw [inversion,he]
  rw [h₃]
  refine (congrArg (· v) h₂.fderiv).trans ?_
  have hs : (∑ i, (x i • ContinuousLinearMap.proj i + x i • ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ)) v =
      2 * (x ⬝ᵥ v) := by
    simp only [sum_apply,add_apply,smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (congrArg (fun r : ℝ => (∑ i, x i * x i)⁻¹ • v + ((-((∑ i, x i * x i)^2)⁻¹) * r) • x) hs).trans ?_
  rw [← he,frame_apply,smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  field_simp

theorem reflection_inversion (hx : x ≠ 0) : reflection (inversion x) = reflection x := by
  have hr := (radius_pos hx).ne'
  have h : radius (inversion x) = (radius x)⁻¹ := UniqueCFT.Kelvin.radius_inv hx
  rw [reflection,reflection,h,inversion,smul_vecMulVec,vecMulVec_smul,smul_smul,smul_smul]
  congr 2
  field_simp

private theorem frame_twice (hx : x ≠ 0) (v : Point 2) : reflection x *ᵥ (reflection x *ᵥ v) = v := by
  have h := reflection_orthogonal hx
  rw [reflection_symm,← same] at h
  rw [mulVec_mulVec,h,one_mulVec]

theorem inversion_bent (hx : x ≠ 0) (a : Fin 3) : fderiv ℝ inversion x (bent a x) = axis a := by
  rw [inversion_fderiv hx,bent_eq hx,mulVec_smul,frame_twice hx,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (radius_pos hx).ne'),one_smul]

/-- The flux density as one entry of the stress. -/
theorem density_eq (hg : Fields G) (l : Fin n → Fin 2) {y : Config 2 n}
    (hd : Function.Injective (Fin.cons x y)) (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    ∑ a, WardFlux.Single.current G l y V a x * fderiv ℝ g x (axis a) =
      singleStress G (vecMulVec (fun a => fderiv ℝ g x (axis a)) (V x)) l y x := by
  rw [singleStress,entry_expansion hg.stress l hd]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [WardFlux.Single.current,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [vecMulVec_apply]
  ring

theorem stress_inversion (hp : G.IsPrimary (fun _ => Δ)) (l : Fin n → Fin 2) {y : Config 2 n}
    (hd : Function.Injective (Fin.cons x y)) (hx : x ≠ 0) (hy : ∀ i, y i ≠ 0) (A : Tensor) :
    singleStress G (reflection x * A * (reflection x).transpose) l (inversion ∘ y) (inversion x) =
      radius x ^ 6 * (∏ i, radius (y i) ^ (2*Δ)) * singleStress G A l y x := by
  have h := (hp _ (Fin.cons (.inr A) (.inl ∘ l)) _ hd).2 fun i => by
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hy i
  rw [Fin.prod_univ_succ] at h
  have h₁ : (inversion ∘ (Fin.cons x y : Config 2 (n+1))) = Fin.cons (inversion x) (inversion ∘ y) :=
    Fin.comp_cons inversion x y
  have h₂ : (fun i => ScalarStressKernel.transform (reflection ((Fin.cons x y : Config 2 (n+1)) i))
      ((Fin.cons (.inr A) (.inl ∘ l) : Fin (n+1) → Fin 2 ⊕ Tensor) i)) =
      Fin.cons (.inr (reflection x * A * (reflection x).transpose)) (.inl ∘ l) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [h₁,h₂] at h
  refine h.trans (congrArg (· * _) (congrArg₂ (· * ·) ?_ rfl))
  change radius x ^ (2 * (((2:ℕ):ℝ) + 1)) = _
  rw [← Real.rpow_natCast]
  congr 1
  norm_num

/-- The charge of a constant velocity in the inverted picture. -/
theorem charge_inversion (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (l : Fin n → Fin 2)
    {y : Config 2 n} (hy : ∀ i, y i ≠ 0) {g : Point 2 → ℝ} (hs : ContDiff ℝ ∞ g)
    (hd : ∀ z ∈ tsupport (fderiv ℝ g), Function.Injective (Fin.cons z y)) (a : Fin 3) :
    localCharge G l (inversion ∘ y) (fun _ => axis a) (g ∘ inversion) =
      (∏ i, radius (y i) ^ (2*Δ)) * localCharge G l y (bent a) g := by
  let S : Set (Point 2) := {0}ᶜ
  have hS : MeasurableSet S := (measurableSet_singleton 0).compl
  have hz : (volume : Measure (Point 2)).restrict S = volume :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton 0))
  have hi : inversion '' S = S := by
    ext u
    refine ⟨?_,fun hu => ⟨inversion u,fun h => hu (UniqueCFT.Kelvin.inv_eq_zero.mp h),
      UniqueCFT.Kelvin.inv_inv u⟩⟩
    rintro ⟨v,hv,rfl⟩ h
    exact hv (UniqueCFT.Kelvin.inv_eq_zero.mp h)
  let F (u : Point 2) : ℝ := ∑ c, WardFlux.Single.current G l (inversion ∘ y) (fun _ => axis a) c u *
    fderiv ℝ (g ∘ inversion) u (axis c)
  have hc := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (f := (inversion : Point 2 → Point 2)) (f' := UniqueCFT.Kelvin.derivative)
    (fun x hx => (UniqueCFT.Kelvin.hasFDerivAt_inv hx).hasFDerivWithinAt)
    UniqueCFT.Kelvin.inv_bijective.1.injOn F
  rw [hi,hz] at hc
  change (∫ u, F u) = _
  rw [hc,localCharge,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Point 2))] with x hx
  have hx : x ≠ 0 := hx
  have hr := (radius_pos hx).ne'
  have hx' : inversion x ≠ 0 := fun h => hx (UniqueCFT.Kelvin.inv_eq_zero.mp h)
  have htwice : inversion (inversion x) = x := UniqueCFT.Kelvin.inv_inv x
  have hrad : radius (inversion x) = (radius x)⁻¹ := UniqueCFT.Kelvin.radius_inv hx
  rw [show |(UniqueCFT.Kelvin.derivative x).det| = (radius x ^ 2)⁻¹ ^ 3 from UniqueCFT.Kelvin.abs_det hx,smul_eq_mul]
  let w : Point 2 := fun c => fderiv ℝ g x (axis c)
  have hlin (v : Point 2) : fderiv ℝ g x v = w ⬝ᵥ v := by
    have hv : v = ∑ c, v c • axis c := by
      funext e
      simp [axis,Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hv,map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hw : (fun c => fderiv ℝ (g ∘ inversion) (inversion x) (axis c)) =
      radius x ^ 2 • (reflection x *ᵥ w) := by
    funext c
    have hf := fderiv_comp (inversion x) (g := g) (f := inversion)
      (hs.differentiable (by simp) _) (UniqueCFT.Kelvin.hasFDerivAt_inv hx').differentiableAt
    rw [hf,ContinuousLinearMap.comp_apply,htwice,inversion_fderiv hx',reflection_inversion hx,hrad,hlin,
      dotProduct_smul,inv_pow,inv_inv,Pi.smul_apply]
    congr 1
    rw [dotProduct_mulVec,← mulVec_transpose,frame_symm]
    simp [axis,dotProduct,Pi.single_apply]
  by_cases h₀ : fderiv ℝ g x = 0
  · have hw₀ : w = 0 := funext fun c => by rw [show w c = fderiv ℝ g x (axis c) from rfl,h₀]; rfl
    have h₁ (c : Fin 3) : fderiv ℝ (g ∘ inversion) (inversion x) (axis c) = 0 := by
      rw [show fderiv ℝ (g ∘ inversion) (inversion x) (axis c) = _ from congrFun hw c,hw₀]
      simp
    simp only [F,h₀,h₁,zero_apply,mul_zero,Finset.sum_const_zero]
  have hinj := hd x (subset_tsupport _ h₀)
  have hinj' : Function.Injective (Fin.cons (inversion x) (inversion ∘ y)) := by
    have h := UniqueCFT.Kelvin.inv_bijective.1.comp hinj
    rwa [show UniqueCFT.Kelvin.inv ∘ (Fin.cons x y : Config 2 (n+1)) = Fin.cons (inversion x) (inversion ∘ y) from
      Fin.comp_cons inversion x y] at h
  rw [density_eq hg l hinj,show F (inversion x) = _ from density_eq hg l hinj' _ _,hw]
  have ht : vecMulVec (radius x ^ 2 • (reflection x *ᵥ w)) (axis a) =
      reflection x * vecMulVec w (bent a x) * (reflection x).transpose := by
    rw [bent_eq hx,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,transpose_transpose,mulVec_smul,
      frame_twice hx,smul_vecMulVec,vecMulVec_smul]
  rw [ht,stress_inversion hp l hinj hx hy]
  have h₂ : (radius x ^ 2)⁻¹ ^ 3 * radius x ^ 6 = 1 := by field_simp
  rw [← mul_assoc,← mul_assoc,h₂,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
