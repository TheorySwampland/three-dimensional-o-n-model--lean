module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Departure

/-! An admissible orientation has an even number of half-edges after
the external labels are included. In particular a disclosed alpha
vacuum has integer half-degrees at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type} [Fintype I] [DecidableEq I]

theorem degree_parity (l : List (I × I)) (v : I) (p : Charge I) (q : ℤ)
    (hp : AtSite v p q) (h : orient l p ≠ 0) :
    ∃ k : ℤ, degree v l + (q : ℝ) = 2 * (k : ℝ) := by
  classical
  induction l generalizing p q with
  | nil =>
    have he : p = 1 := by
      by_contra hn
      exact h (by rw [orient_nil,ite_eq_right hn])
    exact ⟨0,by rw [AtSite.zero v p q hp he,degree]; simp⟩
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    have hh : orient l (p * (evaluation a / evaluation b)) +
        orient l (p * (evaluation b / evaluation a)) ≠ 0 :=
      by rw [← orient_cons]; exact mul_ne_zero two_ne_zero h
    by_cases h₁ : orient l (p * (evaluation a / evaluation b)) = 0
    · rw [h₁,zero_add] at hh
      obtain ⟨k,hk⟩ := ih _ _ (AtSite.bond v p q hp b a) hh
      refine ⟨k + leg v a,?_⟩
      rw [degree]
      push_cast at hk ⊢
      linear_combination hk
    · obtain ⟨k,hk⟩ := ih _ _ (AtSite.bond v p q hp a b) h₁
      refine ⟨k + leg v b,?_⟩
      rw [degree]
      push_cast at hk ⊢
      linear_combination hk

theorem degree_even (l : List (I × I)) (v : I) (h : orient l 1 ≠ 0) :
    ∃ k : ℕ, degree v l = 2 * (k : ℝ) := by
  obtain ⟨k,hk⟩ := degree_parity l v 1 0 (fun z => (zpow_zero z).symm) h
  rw [Int.cast_zero,add_zero] at hk
  have h0 : 0 ≤ k := by
    have hp : 0 ≤ (k : ℝ) := by linarith only [degree_nonneg v l,hk]
    exact_mod_cast hp
  refine ⟨k.toNat,?_⟩
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg h0]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
