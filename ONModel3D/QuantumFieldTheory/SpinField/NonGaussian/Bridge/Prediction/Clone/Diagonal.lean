module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Count

/-! The independent radial contractions have matching multiplicities
at each site. Their weight is the product of the radial factorials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Wick
open scoped ComplexConjugate
variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]
open NormedSpace

def diagonal (π : L → I) (m : ℕ) (x y : L) : ℂ :=
  if π y = π x then (m:ℂ)⁻¹ else 0

def radial (π : L → I) (m : ℕ) : Pair L := fun p =>
  if count π p.1 = count π p.2 then (normal m (count π p.1) : ℂ) else 0

variable {π : L → I} {S T : Finset L} {a b : L} {m : ℕ}

omit [Fintype I] [Fintype L] in
theorem balance_erase (ha : a ∈ S) (hb : b ∈ T) (he : π b = π a) :
    count π (S.erase a) = count π (T.erase b) ↔ count π S = count π T := by
  rw [← count_erase (π := π) ha rfl,← count_erase hb he,add_left_inj]

omit [Fintype L] in
theorem row (π : L → I) (T : Finset L) (hm : 0 < m) (ha : a ∈ S) :
    ∑ b ∈ T, diagonal π m a b * radial π m (S.erase a,T.erase b) =
      radial π m (S,T) := by
  have he (b) (hb : b ∈ T) : diagonal π m a b * radial π m (S.erase a,T.erase b) =
      if π b = π a then (m:ℂ)⁻¹ * (if count π S = count π T then
        (normal m (count π (S.erase a)):ℂ) else 0) else 0 := by
    by_cases h : π b = π a
    · simp only [diagonal,h,ite_true,radial,balance_erase ha hb h]
    simp [diagonal,h]
  rw [Finset.sum_congr rfl he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (count π T (π a):ℂ) * _ = _
  by_cases h : count π S = count π T
  · rw [radial,ite_eq_left h,ite_eq_left h,← h,mul_left_comm]
    have h₁ := congrArg Complex.ofReal (normal_erase hm ha (π := π) rfl)
    push_cast at h₁
    rw [h₁,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]
  simp [radial,h]

theorem exp_diagonal (π : L → I) (hm : 0 < m) :
    exp (kernel (diagonal π m)) (Wick.empty L) = radial π m := by
  refine exp_levels _ _ _ (fun p => p.1.card) ?_ ?_
  · rintro ⟨S,T⟩
    by_cases hs : S = ∅
    · subst S
      simp only [Wick.empty,radial,count_empty,normal_zero,Complex.ofReal_one,
        Finset.card_empty,ite_true,true_and]
      simp [eq_comm (a := (0 : I → ℕ)),count_zero]
    simp [Wick.empty,hs]
  rintro n ⟨S,T⟩
  rw [kernel_apply]
  by_cases he : S.card = n+1
  · rw [ite_eq_left he]
    have hu (a) (ha : a ∈ S) : (S.erase a).card = n := by
      have := Finset.card_erase_add_one ha; omega
    rw [Finset.sum_congr rfl (g := fun _ => radial π m (S,T))
      (fun a ha => by simp only [hu a ha,ite_true]; exact row π T hm ha)]
    rw [Finset.sum_const,nsmul_eq_mul,he]
  rw [ite_eq_right he]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hn : (S.erase a).card ≠ n := by have := Finset.card_erase_add_one ha; omega
  simp only [ite_eq_right hn,mul_zero,Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
