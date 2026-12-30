module

public import UniqueCFT.Analysis.Rigidity.Ward.Dilation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A finite special conformal motion transports a kernel that satisfies the Ward law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open UniqueCFT.Rigidity.Ward (Kernel WardLaw Joint Velocity flow drive slot Position)
open UniqueCFT.Rigidity.Profile (Config separation place)
open Finset Set
open scoped Matrix

section Curve

/-- The denominator of a special conformal motion. -/
def factor (c x : Position) (t : ℝ) : ℝ := 1+2*t*(c ⬝ᵥ x)+t^2*(c ⬝ᵥ c)*(x ⬝ᵥ x)

/-- The special conformal motion of one point. -/
def bend (c x : Position) (t : ℝ) : Position := (factor c x t)⁻¹ • (x+(t*(x ⬝ᵥ x)) • c)

theorem bend_zero (c x : Position) : bend c x 0 = x := by
  simp only [bend,factor,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,inv_one,one_smul,zero_smul]

theorem bend_square (c x : Position) {t : ℝ} (h : factor c x t ≠ 0) :
    bend c x t ⬝ᵥ bend c x t = (x ⬝ᵥ x)/factor c x t := by
  have h₁ : (x+(t*(x ⬝ᵥ x)) • c) ⬝ᵥ (x+(t*(x ⬝ᵥ x)) • c) = (x ⬝ᵥ x)*factor c x t := by
    simp only [factor,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm x c]
    ring
  rw [bend,dotProduct_smul,smul_dotProduct,h₁,smul_eq_mul,smul_eq_mul]
  field_simp

theorem bend_distance (c x y : Position) {t : ℝ} (hx : factor c x t ≠ 0) (hy : factor c y t ≠ 0) :
    (bend c x t-bend c y t) ⬝ᵥ (bend c x t-bend c y t) =
      ((x-y) ⬝ᵥ (x-y))/(factor c x t*factor c y t) := by
  have hc : bend c x t ⬝ᵥ bend c y t = (factor c x t)⁻¹*(factor c y t)⁻¹*
      (x ⬝ᵥ y+t*(y ⬝ᵥ y)*(c ⬝ᵥ x)+t*(x ⬝ᵥ x)*(c ⬝ᵥ y)+t^2*(x ⬝ᵥ x)*(y ⬝ᵥ y)*(c ⬝ᵥ c)) := by
    simp only [bend,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm x c]
    ring
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,bend_square c x hx,bend_square c y hy,
    dotProduct_comm (bend c y t),hc,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x]
  rw [eq_div_iff (mul_ne_zero hx hy)]
  field_simp
  simp only [factor]
  ring

theorem factor_deriv (c x : Position) (t : ℝ) :
    HasDerivAt (factor c x) (2*(c ⬝ᵥ x)+2*t*(c ⬝ᵥ c)*(x ⬝ᵥ x)) t := by
  have h₁ := (((hasDerivAt_id' t).const_mul 2).mul_const (c ⬝ᵥ x)).const_add 1
  have h₂ := (((hasDerivAt_id' t).fun_pow 2).mul_const (c ⬝ᵥ c)).mul_const (x ⬝ᵥ x)
  refine (h₁.add h₂).congr_deriv ?_
  norm_num

theorem bend_pair (c x : Position) {t : ℝ} (h : factor c x t ≠ 0) :
    2*(c ⬝ᵥ bend c x t) = (2*(c ⬝ᵥ x)+2*t*(c ⬝ᵥ c)*(x ⬝ᵥ x))/factor c x t := by
  rw [bend,dotProduct_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp

theorem bend_deriv (c x : Position) {t : ℝ} (h : factor c x t ≠ 0) :
    HasDerivAt (bend c x) ((⟨0,c⟩ : Velocity).field (bend c x t)) t := by
  have h₁ := (factor_deriv c x t).fun_inv h
  have h₂ : HasDerivAt (fun s : ℝ => x+(s*(x ⬝ᵥ x)) • c) ((x ⬝ᵥ x) • c) t := by
    have := (((hasDerivAt_id' t).mul_const (x ⬝ᵥ x)).smul_const c).const_add x
    rwa [one_mul] at this
  refine (h₁.fun_smul h₂).congr_deriv ?_
  rw [Velocity.field,Velocity.scale,bend_square c x h,zero_sub,bend_pair c x h,bend]
  rw [smul_smul,smul_smul,add_comm]
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

end Curve

section Transport

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {K : Kernel ι E V}

theorem curve_transport (hk : WardLaw D K) (hs : ∀ y ∈ (separation ι).region, Joint K y) (Y : Velocity)
    {X : ℝ → Config ι} {l : ι → ℝ → ℝ} (hX : ∀ t ∈ Icc (0:ℝ) 1, X t ∈ (separation ι).region ∧
      HasDerivAt X (Y.motion (X t)) t ∧ ∀ i, HasDerivAt (l i) (-Y.scale (place (X t) i)) t)
    (hl : ∀ i, l i 0 = 0) (v : ι → E) :
    K (X 0) v = Real.exp (-(3*∑ i, l i 1)) • K (X 1) (fun i => flow D (l i 1) (v i)) := by
  let w (t : ℝ) (i : ι) := flow D (l i t) (v i)
  let f (t : ℝ) := Real.exp (-(3*∑ i, l i t)) • K (X t) (w t)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    obtain ⟨h₁,h₂,h₃⟩ := hX t ht
    have hw : HasDerivAt w (fun i => (-Y.scale (place (X t) i)) • D (w t i)) t := by
      refine hasDerivAt_pi.mpr fun i => ?_
      have h₄ := ((UniqueCFT.Rigidity.Ward.flow_deriv' D (l i t)).scomp t (h₃ i)).clm_apply
        (hasDerivAt_const t (v i))
      rw [map_zero,add_zero] at h₄
      exact h₄
    have hK := ((hs _ h₁).diff (w t)).hasFDerivAt.comp_hasDerivAt t (h₂.prodMk hw)
    have hsum : fderiv ℝ (Function.uncurry K) (X t,w t) (Y.motion (X t),
        fun i => (-Y.scale (place (X t) i)) • D (w t i)) =
          -(3*∑ i, Y.scale (place (X t) i)) • K (X t) (w t) := by
      have h₅ : ((Y.motion (X t),fun i => (-Y.scale (place (X t) i)) • D (w t i)) : Config ι × (ι → E)) =
          (Y.motion (X t),0)+(0,fun i => (-Y.scale (place (X t) i)) • D (w t i)) := by
        rw [Prod.mk_add_mk,add_zero,zero_add]
      rw [h₅,map_add,(hs _ h₁).deriv_motion (hk _ h₁ Y),(hs _ h₁).deriv_slots,drive,← sum_add_distrib,
        neg_smul,mul_smul,sum_smul,smul_sum,← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [(hs _ h₁).smul,smul_sub,slot,neg_smul,smul_comm]
      abel
    have he := (((HasDerivAt.fun_sum fun i (_ : i ∈ (univ : Finset ι)) => h₃ i).const_mul 3).fun_neg.exp).fun_smul hK
    refine he.congr_deriv ?_
    rw [Function.comp_apply,hsum,smul_smul]
    change _ • K (X t) (w t)+_ • K (X t) (w t) = 0
    rw [← add_smul,sum_neg_distrib]
    ring_nf
    exact zero_smul ℝ _
  have hc := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  have h₀ : f 0 = K (X 0) v := by
    change Real.exp (-(3*∑ i, l i 0)) • K (X 0) (fun i => flow D (l i 0) (v i)) = _
    simp only [hl,sum_const_zero,mul_zero,neg_zero,Real.exp_zero,one_smul,UniqueCFT.Rigidity.Ward.flow_zero,
      one_apply_eq_self]
  rw [← h₀,← hc]

/-- Transport by a special conformal motion that stays away from its singular point. -/
theorem bend_transport (hk : WardLaw D K) (hs : ∀ y ∈ (separation ι).region, Joint K y) (c : Position)
    {x : Config ι} (hx : Function.Injective (place x))
    (hf : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 < factor c (place x i) t) (v : ι → E) :
    (fun j => bend c (place x j.1) 1 j.2 : Config ι) ∈ (separation ι).region ∧
      K x v = Real.exp (-(3*∑ i, Real.log (factor c (place x i) 1))) •
        K (fun j => bend c (place x j.1) 1 j.2) (fun i => flow D (Real.log (factor c (place x i) 1)) (v i)) := by
  let X (t : ℝ) : Config ι := fun j => bend c (place x j.1) t j.2
  have hsep (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : X t ∈ (separation ι).region := by
    change 0 < UniqueCFT.Rigidity.Profile.least (X t)
    obtain ⟨i,j,hij,he⟩ := UniqueCFT.Rigidity.Profile.least_eq (X t)
    rw [he]
    refine dist_pos.mpr fun h => hij (hx ?_)
    have h₁ : bend c (place x i) t = bend c (place x j) t := h
    have h₂ := bend_distance c (place x i) (place x j) (hf i t ht).ne' (hf j t ht).ne'
    rw [h₁,sub_self,zero_dotProduct] at h₂
    have h₃ := (div_eq_zero_iff.mp h₂.symm).resolve_right (mul_pos (hf i t ht) (hf j t ht)).ne'
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h₃)
  refine ⟨hsep 1 (right_mem_Icc.mpr zero_le_one),?_⟩
  have h := curve_transport hk hs ⟨0,c⟩ (X := X) (l := fun i t => Real.log (factor c (place x i) t))
    (fun t ht => ⟨hsep t ht,?_,fun i => ?_⟩) (fun i => ?_) v
  · have h₀ : X 0 = x := by
      funext j
      change bend c (place x j.1) 0 j.2 = _
      rw [bend_zero]
      rfl
    rw [h₀] at h
    exact h
  · refine hasDerivAt_pi.mpr fun j => ?_
    exact hasDerivAt_pi.mp (bend_deriv c (place x j.1) (hf j.1 t ht).ne') j.2
  · refine ((factor_deriv c (place x i) t).log (hf i t ht).ne').congr_deriv ?_
    rw [← bend_pair c _ (hf i t ht).ne']
    change 2*(c ⬝ᵥ bend c (place x i) t) = -(0-2*(c ⬝ᵥ bend c (place x i) t))
    ring
  · simp only [factor,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
      Real.log_one]

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
