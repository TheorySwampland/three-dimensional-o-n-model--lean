module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Bound

/-! Sum the possible orders of four marks on the same physical path.
Projection to the finite graph need not be injective on the labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open StatisticalMechanics.Susceptibility.Average

variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem time_four_bound (p : I → V) (a b c d : I) {Q : ℝ}
    (hq : ∀ i j k l : I, ({i,j,k,l} : Multiset I) = {a,b,c,d} →
      quartic R (p i) (p j) (p k) (p l) ≤ Q) :
    expectation R (time (p a) * time (p b) * time (p c) * time (p d)) ≤ 48 * Q := by
  have h₄ (i j k l : I) (he : ({i,j,k,l} : Multiset I) = {a,b,c,d}) :
      four R (p i) (p j) (p k) (p l) (partition R) full ≤ R.Z 1 * Q :=
    (four_bound R _ _ _ _).trans (mul_le_mul_of_nonneg_left (hq i j k l he) (R.Z_pos 1).le)
  have h₃ (i j k l : I) (he : ({i,j,k,l} : Multiset I) = {a,b,c,d}) :
      three R (p i) (p j) (p k) (time (p l) * partition R) full ≤ 4 * (R.Z 1 * Q) := by
    rw [three_full_time]
    refine (add_le_add (add_le_add (add_le_add (h₄ _ _ _ _ ?_) (h₄ _ _ _ _ ?_))
      (h₄ _ _ _ _ ?_)) (h₄ _ _ _ _ he)).trans_eq (by ring)
    all_goals rw [← he]; simp only [Multiset.insert_eq_cons,← Multiset.singleton_add]; ac_rfl
  have h₂ : two R (p a) (p b) (time (p c) * (time (p d) * partition R)) full ≤
      12 * (R.Z 1 * Q) := by
    rw [two_full_time]
    refine (add_le_add (add_le_add (h₃ _ _ _ _ ?_) (h₃ _ _ _ _ ?_))
      (h₃ _ _ _ _ rfl)).trans_eq (by ring)
    all_goals simp only [Multiset.insert_eq_cons,← Multiset.singleton_add]; ac_rfl
  rw [expectation_apply,div_le_iff₀ (R.Z_pos 1)]
  simp only [mul_assoc]
  rw [two_times]
  change 2 * (2 * two R (p a) (p b) (time (p c) * (time (p d) * partition R)) full) ≤ _
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
