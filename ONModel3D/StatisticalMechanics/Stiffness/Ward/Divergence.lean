module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Current

/-! The current is conserved in the twist kernel. The contact term of the
kernel cancels the variation of one current under a rotation of one site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

/-- The discrete divergence of the twist kernel in its first index. -/
theorem twist_divergence (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (hS : S.adjoint = -S) (j : Fin 3)
    (hc : contact β ν T S j = contact β ν S T j) (y : Site) :
    ∑ i : Fin 3, (twist β ν T S i j y - twist β ν T S i j (y + Pi.single i 1)) = 0 := by
  have h := integral_divergence_current (β := β) (T := T) (S := S) ht j 0 y
  simp only [← flux_single,integral_flux_current ht hg hT hS,Finsupp.single_apply,
    sub_zero] at h
  have hs : ∑ i : Fin 3, ((if i = j ∧ y = 0 then
      (contact β ν T S i + contact β ν S T i) / 2 else 0) -
        if i = j ∧ y + Pi.single i 1 = 0 then
          (contact β ν T S i + contact β ν S T i) / 2 else 0) =
      (if 0 = y then 1 else 0) * contact β ν T S j -
        (if 0 = y + Pi.single j 1 then 1 else 0) * contact β ν S T j := by
    rw [Finset.sum_eq_single j]
    · simp only [true_and,eq_comm (a := (0 : Site)),← hc]
      split_ifs <;> ring
    · intro i _ hi
      simp [hi]
    · simp
  calc
    _ = (∑ i : Fin 3, ((if i = j ∧ y = 0 then
          (contact β ν T S i + contact β ν S T i) / 2 else 0) -
        if i = j ∧ y + Pi.single i 1 = 0 then
          (contact β ν T S i + contact β ν S T i) / 2 else 0)) -
        ∑ i : Fin 3, (pairing β ν T S i j y - pairing β ν T S i j (y + Pi.single i 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [twist_eq,twist_eq]
      ring
    _ = 0 := by rw [hs,← h,sub_self]

/-- The diagonal case needs no symmetry of the state. -/
theorem twist_divergence_self (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (j : Fin 3) (y : Site) :
    ∑ i : Fin 3, (twist β ν T T i j y - twist β ν T T i j (y + Pi.single i 1)) = 0 :=
  twist_divergence ht hg hT hT j rfl y

/-- Exchanging the two currents reflects the displacement. -/
theorem twist_swap (ht : IsTranslationInvariant ν) (i j : Fin 3) (y : Site) :
    twist β ν T S i j y = twist β ν S T j i (-y) := by
  rw [twist_eq,twist_eq]
  congr 1
  · simp only [neg_eq_zero,eq_comm (a := i)]
    split_ifs with h
    · rw [h.1]
      ring
    · rfl
  · rw [← zero_sub y,← integral_currents ht,pairing]
    simp only [mul_comm]

/-- The discrete divergence of the diagonal twist kernel in its second index. -/
theorem twist_divergence_right (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (i : Fin 3) (y : Site) :
    ∑ j : Fin 3, (twist β ν T T i j y - twist β ν T T i j (y - Pi.single j 1)) = 0 := by
  rw [← twist_divergence_self (β := β) ht hg hT i (-y)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [twist_swap ht,twist_swap ht (i := i) (y := y - _),neg_sub,
    sub_eq_neg_add (Pi.single j 1 : Site) y]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
