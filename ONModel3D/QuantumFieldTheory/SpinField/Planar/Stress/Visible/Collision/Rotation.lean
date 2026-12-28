module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Coefficient

/-!
# Angular responses to two divergences
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision

open Matrix

variable {C D : Coefficient} {M : Tensor}

def rotation (C : Coefficient) (R : Tensor) (k l : Fin 3) : ℝ :=
  ∑ a, ∑ j, R j a * C a j k l

theorem SymmetricHead.rotation_zero (hc : SymmetricHead C)
    {R : Tensor} (hR : R.transpose = -R) (k l : Fin 3) :
    rotation C R k l = 0 := by
  apply neg_eq_self.mp
  simp only [rotation, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have he : R a j = - R j a := congrFun (congrFun hR j) a
  rw [hc a j k l, he, neg_mul]

def turn (i j : Fin 3) : Tensor :=
  Matrix.single i j 1 - Matrix.single j i 1

theorem turn_skew (i j : Fin 3) : (turn i j).transpose = -turn i j := by
  simp [turn]

theorem rotation_turn (C : Coefficient) (i j k l : Fin 3) :
    rotation C (turn i j) k l = C j i k l - C i j k l := by
  simp [rotation, turn, Matrix.single_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, ite_and]

theorem symmetricHead_of_rotation (h : ∀ R : Tensor, R.transpose = -R →
    ∀ k l, rotation C R k l = 0) : SymmetricHead C := by
  intro i j k l
  have he := h (turn j i) (turn_skew j i) k l
  rwa [rotation_turn, sub_eq_zero] at he

/-- The real rotation generators commute with no nonzero traceless
symmetric matrix. -/
theorem zero_of_commutes (hm : M.IsSymm) (ht : M.trace = 0)
    (he : ∀ R : Tensor, R.transpose = -R → M * R = R * M) : M = 0 := by
  have hdiag (i j : Fin 3) : M i i = M j j := by
    by_cases hij : i = j
    · subst i
      rfl
    have h := congrFun (congrFun (he (turn i j) (turn_skew i j)) i) j
    simpa [turn, Matrix.mul_sub, Matrix.sub_mul, hij, Ne.symm hij] using h
  have h₀ : M 0 0 = 0 := by
    rw [Matrix.trace_fin_three, hdiag 1 0, hdiag 2 0] at ht
    linarith
  ext i j
  change M i j = 0
  by_cases hij : i = j
  · subst j
    exact (hdiag i 0).trans h₀
  have h := congrFun (congrFun (he (turn i j) (turn_skew i j)) i) i
  have hsym : M j i = M i j := congrFun (congrFun hm.eq i) j
  simp [turn, Matrix.mul_sub, Matrix.sub_mul, hij, hsym] at h
  linarith

/-- A conserved tensor with zero rotational action has zero traceless
two-point pairing with itself. -/
theorem zero_of_contact (h : Compatible C D)
    (hc : SymmetricTail C) (hd : SymmetricTail D) (hz : SymmetricHead D)
    (hm : M.IsSymm) (ht : M.trace = 0)
    (hr : ∀ R : Tensor, R.transpose = -R → ∀ k l,
      rotation C R k l = (M * R - R * M) k l) : M = 0 := by
  have he := h.symmetric hc hd hz
  refine zero_of_commutes hm ht fun R hR => ?_
  rw [← sub_eq_zero]
  ext k l
  change (M * R - R * M) k l = 0
  rw [← hr R hR k l, he.rotation_zero hR]

theorem zero_of_flux (h : Compatible C D)
    (hc : SymmetricTail C) (hd : SymmetricTail D)
    (hz : ∀ R : Tensor, R.transpose = -R → ∀ k l, rotation D R k l = 0)
    (hm : M.IsSymm) (ht : M.trace = 0)
    (hr : ∀ R : Tensor, R.transpose = -R → ∀ k l,
      rotation C R k l = (M * R - R * M) k l) : M = 0 :=
  zero_of_contact h hc hd (symmetricHead_of_rotation hz) hm ht hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision
end
