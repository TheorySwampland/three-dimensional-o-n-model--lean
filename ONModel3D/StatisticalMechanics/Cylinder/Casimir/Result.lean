module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Energy

/-! Existence, uniqueness and positivity of the Casimir scalar with
one term for each unordered plane, as in doubling/oscillator.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

theorem exists_casimir (hR : IsType R) : ∃ c : ℝ, HasCasimir R c := by
  obtain ⟨z, hz⟩ := (regular_type hR).scalar hR.1
  obtain ⟨v, hv⟩ := unit d
  have he := operator_energy hR v
  rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow,
    mul_one] at he
  refine ⟨∑ i, ∑ j ∈ Ioi i, ‖D hR i j v‖ ^ 2, of_equation hR fun x => ?_⟩
  rw [← he, ← hz, Regular.operator_apply]
  rfl

theorem existsUnique_casimir (hR : IsType R) : ∃! c : ℝ, HasCasimir R c := by
  obtain ⟨c, hc⟩ := exists_casimir hR
  exact ⟨c, hc, fun _ h => unique h hc⟩

theorem ordered_energy (hR : IsType R) (hc : HasCasimir R c) (v : Carrier d) :
    (∑ i, ∑ j, ‖D hR i j v‖ ^ 2) = 2 * (c * ‖v‖ ^ 2) := by
  rw [ordered, energy hR hc, two_mul]
  · intro i; simp [D_self]
  · intro i j; rw [D_swap hR i j, LinearMap.neg_apply, norm_neg]

theorem norm_sq_le (hR : IsType R) (hc : HasCasimir R c) (i j : Fin N) (v : Carrier d) :
    ‖D hR i j v‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by
  rw [← energy hR hc]
  have hl (a b : Fin N) (hab : a < b) :
      ‖D hR a b v‖ ^ 2 ≤ ∑ i, ∑ j ∈ Ioi i, ‖D hR i j v‖ ^ 2 :=
    (single_le_sum (f := fun k => ‖D hR a k v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_Ioi.mpr hab)).trans
        (single_le_sum (f := fun i => ∑ j ∈ Ioi i, ‖D hR i j v‖ ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
  rcases lt_trichotomy i j with h | h | h
  · exact hl i j h
  · subst j
    rw [D_self, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [D_swap hR j i, LinearMap.neg_apply, norm_neg]
  exact hl j i h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
