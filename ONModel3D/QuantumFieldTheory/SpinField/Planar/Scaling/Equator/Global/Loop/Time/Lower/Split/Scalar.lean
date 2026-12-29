module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product

/-! Irreducibility on each factor implies irreducibility on the two completed legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

/-- An operator commuting with an algebra and its commutant has
scalar matrix entries along that leg of a tensor representation. -/
theorem scalar_entry {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ha : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (r : (H →L[ℂ] H) → K →L[ℂ] K) (hs : ∀ a, r (star a) = star (r a))
    (f g : H →L[ℂ] K) (hf : ∀ (a : H →L[ℂ] H) x, f (a x) = r a (f x))
    (hg : ∀ (a : H →L[ℂ] H) x, g (a x) = r a (g x)) (T : K →L[ℂ] K)
    (ht : ∀ a, a ∈ A ∨ a ∈ A.commutant → Commute (r a) T) :
    ∃ c : ℂ, ∀ x y, inner ℂ (f x) (T (g y)) = c * inner ℂ x y := by
  let D := f.adjoint.comp (T.comp g)
  have he (x y : H) : inner ℂ x (D y) = inner ℂ (f x) (T (g y)) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have hc (a : H →L[ℂ] H) (h : a ∈ A ∨ a ∈ A.commutant) : Commute a D := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left,
      he,he,← ContinuousLinearMap.star_eq_adjoint,hf,hs,hg,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (inner ℂ (f x)) (DFunLike.congr_fun (ht a h).eq (g y))
  have hr : D ∈ A := by
    rw [← A.commutant_commutant]
    exact VonNeumannAlgebra.mem_commutant_iff.mpr fun a h => hc a (.inr h)
  obtain ⟨c,hc'⟩ := ha D hr (VonNeumannAlgebra.mem_commutant_iff.mpr fun a h => hc a (.inl h))
  exact ⟨c,fun x y => by rw [← he,hc',smul_apply,one_apply_eq_self,
    inner_smul_right]⟩

theorem scalar_rep (hΩ : ‖Ω‖ = 1)
    (ha : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hb : ∀ b ∈ B, b ∈ B.commutant → ∃ c : ℂ, b = c • (1 : H →L[ℂ] H))
    (T : Product H →L[ℂ] Product H)
    (ht : ∀ a, a ∈ A ∨ a ∈ A.commutant → Commute (rep a 1) T)
    (hu : ∀ b, b ∈ B ∨ b ∈ B.commutant → Commute (rep 1 b) T) :
    ∃ c : ℂ, T = c • (1 : Product H →L[ℂ] Product H) := by
  obtain ⟨c,hc⟩ := scalar_entry hb (rep 1) (fun b => by rw [rep_star,star_one])
    (second Ω) (second Ω) (fun b y => (rep_pair 1 b Ω y).symm)
    (fun b y => (rep_pair 1 b Ω y).symm) T hu
  refine ⟨c,ext_rep ?_⟩
  intro x y
  apply ext_inner_left ℂ
  refine total_pair (P := fun z => inner ℂ z (T (pair x y)) =
    inner ℂ z ((c • (1 : Product H →L[ℂ] Product H)) (pair x y)))
    (isClosed_eq (by fun_prop) (by fun_prop))
    (fun _ _ h k => by rw [inner_add_left,inner_add_left,h,k]) ?_
  intro u v
  obtain ⟨d,hd⟩ := scalar_entry ha (fun a => rep a 1) (fun a => by rw [rep_star,star_one])
    (first v) (first y) (fun a z => (rep_pair a 1 z v).symm)
    (fun a z => (rep_pair a 1 z y).symm) T ht
  simp only [first_apply] at hd
  simp only [second_apply] at hc
  have he := hd Ω Ω
  simp [hc,inner_self_eq_norm_sq_to_K,hΩ] at he
  rw [hd,smul_apply,one_apply_eq_self,inner_smul_right,inner_pair,
    ← he,mul_assoc,mul_comm (inner ℂ v y)]

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
