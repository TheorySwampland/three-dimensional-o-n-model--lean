module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! The separated correlations of a table and their invariance under
motions. A motion multiplies every field by a power of its local
dilation factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT MvPolynomial
open Critical.Interaction (Kernel)
open Stress (Tensor magneticExtension magneticExtension_spin)

namespace Table

variable {K : Kernel 2} {Δ : ℝ} {U : Set (Point 2)} {S T : Table}
    {s : Finset (Fin 2 × Point 2)}

def entry (K : Kernel 2) (s : Finset (Fin 2 × Point 2)) : ℝ :=
  K s.card (fun i => (s.equivFin.symm i).val.1) (fun i => (s.equivFin.symm i).val.2)

/-- The separated correlation function, extended linearly to tables. -/
def value (K : Kernel 2) : Table →ₗ[ℝ] ℝ :=
  (basisMonomials (Fin 2 × Point 2) ℝ).constr ℝ fun m => entry K m.support

theorem value_word (K : Kernel 2) (s : Finset (Fin 2 × Point 2)) :
    value K (word s) = entry K s := by
  classical
  let m : (Fin 2 × Point 2) →₀ ℕ := ∑ v ∈ s, Finsupp.single v 1
  have hm : m.support = s := by
    ext w
    rw [Finsupp.mem_support_iff,Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply,Finset.sum_ite_eq']
    by_cases h : w ∈ s <;> simp [h]
  have he : word s = basisMonomials (Fin 2 × Point 2) ℝ m := by
    rw [coe_basisMonomials]
    exact (monomial_sum_one s fun v => Finsupp.single v 1).symm
  rw [he,value,Module.Basis.constr_basis,hm]

/-- Correlation functions do not depend on the order of the fields. -/
def Symmetric (K : Kernel 2) : Prop := ∀ n l (x : Config 2 n), Function.Injective x →
  ∀ π : Equiv.Perm (Fin n), K n (l ∘ π) (x ∘ π) = K n l x

theorem symmetric (hK : (magneticExtension K).IsConformal fun _ => Δ) : Symmetric K := by
  intro n l x hx π
  have h : magneticExtension K n (.inl ∘ (l ∘ π)) (x ∘ π) = magneticExtension K n (.inl ∘ l) x :=
    hK.permutation n (.inl ∘ l) x hx π
  exact (congrFun (magneticExtension_spin K n (l ∘ π)) (x ∘ π)).symm.trans
    (h.trans (congrFun (magneticExtension_spin K n l) x))

theorem entry_eq (hK : Symmetric K) (hi : Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2)))
    {n : ℕ} (e : Fin n ≃ s) : K n (fun i => (e i).val.1) (fun i => (e i).val.2) = entry K s := by
  have hn : n = s.card := by simpa using Fintype.card_congr e
  subst hn
  have hx : Function.Injective fun i => (s.equivFin.symm i).val.2 := fun i j h =>
    s.equivFin.symm.injective (Subtype.ext (hi (s.equivFin.symm i).property
      (s.equivFin.symm j).property h))
  have hπ (i) : s.equivFin.symm ((e.trans s.equivFin) i) = e i := s.equivFin.symm_apply_apply _
  have h : K s.card (fun i => (s.equivFin.symm ((e.trans s.equivFin) i)).val.1)
      (fun i => (s.equivFin.symm ((e.trans s.equivFin) i)).val.2) = entry K s :=
    hK _ (fun i => (s.equivFin.symm i).val.1) _ hx (e.trans s.equivFin)
  simp only [hπ] at h
  exact h

/-- Covariance under one motion. -/
theorem kernel_motion (hK : (magneticExtension K).IsConformal fun _ => Δ) (h : Motion)
    {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x)
    (hp : ∀ i, x i ≠ h.pole) :
    (∏ i, h.weight (x i)^Δ) * K n l (h.map ∘ x) = K n l x := by
  have h₀ := hK.primary n (.inl ∘ l) _ (fun i j e => hx (sub_left_injective e) :
    Function.Injective fun i => x i - h.pole)
  have h₁ := h₀.2 fun i => sub_ne_zero.mpr (hp i)
  have h₂ := (hK.primary n (.inl ∘ l) _ ((Stress.Insertion.Radial.inv_injective.comp fun i j e =>
    hx (sub_left_injective e) : Function.Injective (inversion ∘ fun i => x i - h.pole)))).1
      h.frame h.base h.scale h.orth h.pos
  have h₃ := (hK.primary n (.inl ∘ l) x hx).1 1 (-h.pole) 1 (by simp) one_pos
  have ht (O : Tensor) : ScalarStressKernel.transform O ∘ (.inl ∘ l) =
      (.inl ∘ l : Fin n → Fin 2 ⊕ Tensor) := rfl
  have ht' : (fun i => ScalarStressKernel.transform (reflection (x i - h.pole))
      ((.inl ∘ l : Fin n → Fin 2 ⊕ Tensor) i)) = .inl ∘ l := rfl
  rw [ht] at h₂ h₃
  rw [ht'] at h₁
  simp only [magneticExtension_spin,ScalarStressKernel.dimension,Function.comp_apply,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.one_rpow,one_mul,
    Matrix.one_mulVec,one_smul,← sub_eq_add_neg] at h₁ h₂ h₃
  have hm : h.map ∘ x = fun i => h.scale • h.frame.mulVec (inversion (x i - h.pole)) + h.base :=
    funext fun i => add_comm _ _
  rw [hm,h₂]
  change _ * (_ * K n l (inversion ∘ fun i => x i - h.pole)) = _
  rw [h₁,h₃,← mul_assoc,← mul_assoc]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  have hw (i : Fin n) : h.weight (x i)^Δ =
      h.scale^Δ * (radius (x i - h.pole)^(2*Δ))⁻¹ := by
    have hr := Motion.offset (hp i)
    rw [Motion.weight,Real.div_rpow h.pos.le (by positivity),div_eq_mul_inv,
      ← Real.rpow_two,← Real.rpow_mul hr.le]
  rw [Finset.prod_congr rfl fun i _ => hw i,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Finset.prod_inv_distrib,Real.rpow_neg h.pos.le,
    mul_comm (n:ℝ),Real.rpow_mul_natCast h.pos.le]
  have h₄ : 0 < h.scale^Δ := Real.rpow_pos_of_pos h.pos _
  have h₅ : 0 < ∏ i, radius (x i - h.pole)^(2*Δ) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (Motion.offset (hp i)) _
  field_simp

/-- A weighted map which preserves the kernel preserves the values. -/
theorem value_push (hs : Symmetric K) {f : Point 2 → Point 2} {u : Point 2 → ℝ}
    (hf : Set.InjOn f U)
    (hK : ∀ {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n}, Function.Injective x →
      (∀ i, x i ∈ U) → (∏ i, u (x i)) * K n l (f ∘ x) = K n l x)
    (hT : T ∈ Clean U) : value K (push f u T) = value K T := by
  classical
  refine clean_induction (p := fun T => value K (push f u T) = value K T) hT
    (fun s hu hi => ?_) (by rw [map_zero,map_zero])
    (fun _ _ h₁ h₂ => by rw [map_add,map_add,map_add,h₁,h₂])
    (fun a _ h => by rw [map_smul,map_smul,map_smul,h])
  have hinj : Function.Injective fun v : s => Prod.map id f v.val := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ he
    have he' : (i,f x) = (j,f y) := he
    exact Subtype.ext (Prod.ext (Prod.ext_iff.mp he').1 (hf (hu _ hx) (hu _ hy) (Prod.ext_iff.mp he').2))
  let e : s ≃ (s.image (Prod.map id f) : Finset (Fin 2 × Point 2)) :=
    Equiv.ofBijective (fun v => ⟨Prod.map id f v.val,Finset.mem_image_of_mem _ v.property⟩)
      ⟨fun v w he => hinj (congrArg Subtype.val he),fun ⟨w,hw⟩ => by
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
        exact ⟨⟨v,hv⟩,rfl⟩⟩
  have hj : Set.InjOn Prod.snd
      ((s.image (Prod.map id f) : Finset (Fin 2 × Point 2)) : Set (Fin 2 × Point 2)) := by
    rintro _ hv' _ hw' he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv')
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw')
    exact congrArg _ (hi hv hw (hf (hu v hv) (hu w hw) he))
  have hx : Function.Injective fun i => (s.equivFin.symm i).val.2 := fun i j he =>
    s.equivFin.symm.injective (Subtype.ext (hi (s.equivFin.symm i).property
      (s.equivFin.symm j).property he))
  rw [push_word _ hf hu,map_smul,value_word,value_word,
    ← entry_eq hs hj (s.equivFin.symm.trans e),smul_eq_mul]
  have hprod : ∏ v ∈ s, u v.2 = ∏ i, u (s.equivFin.symm i).val.2 := by
    rw [← Finset.prod_attach]
    exact (Equiv.prod_comp s.equivFin.symm (fun v : s => u v.val.2)).symm
  rw [hprod]
  exact hK _ hx fun i => hu _ (s.equivFin.symm i).property

/-- A primary field of dimension `Δ` moves with this weight. -/
def act (Δ : ℝ) (h : Motion) : Table →ₐ[ℝ] Table := push h.map fun x => h.weight x^Δ

theorem value_act (hK : (magneticExtension K).IsConformal fun _ => Δ) (h : Motion)
    (hT : T ∈ Clean U) (hp : h.pole ∉ U) : value K (act Δ h T) = value K T := by
  have hne {x : Point 2} (hx : x ∈ U) : x ≠ h.pole := fun he => hp (he ▸ hx)
  exact value_push (symmetric hK) (fun x hx y hy he => Motion.injective (hne hx) (hne hy) he)
    (fun l _ hx hu => kernel_motion hK h l hx fun i => hne (hu i)) hT

theorem clean_act (h : Motion) (hT : T ∈ Clean U) (hp : h.pole ∉ U) :
    act Δ h T ∈ Clean (h.map '' U) :=
  clean_push _ (fun _ hx _ hy he => Motion.injective (fun hh => hp (hh ▸ hx))
    (fun hh => hp (hh ▸ hy)) he) hT

/-- An isometry acts without a weight. -/
theorem value_isometry (hK : (magneticExtension K).IsConformal fun _ => Δ) (O : Tensor)
    (hO : O.transpose * O = 1) (v : Point 2) (hT : T ∈ Clean U) :
    value K (push (fun x => O.mulVec x + v) (fun _ => 1) T) = value K T := by
  have hi : Function.Injective fun x : Point 2 => O.mulVec x + v := by
    intro x y h
    have ht := congrArg (O.transpose.mulVec ·) (add_right_cancel h)
    simpa only [Matrix.mulVec_mulVec,hO,Matrix.one_mulVec] using ht
  refine value_push (symmetric hK) hi.injOn (fun {n} l x hx _ => ?_) hT
  have h := (hK.primary n (.inl ∘ l) x hx).1 O v 1 hO one_pos
  have ht : ScalarStressKernel.transform O ∘ (.inl ∘ l) =
      (.inl ∘ l : Fin n → Fin 2 ⊕ Tensor) := rfl
  rw [ht] at h
  simp only [magneticExtension_spin,Real.one_rpow,one_mul,one_smul] at h
  rw [Finset.prod_const_one,one_mul]
  exact h

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
