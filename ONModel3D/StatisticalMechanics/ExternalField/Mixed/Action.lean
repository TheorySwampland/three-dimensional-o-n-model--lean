module

public import ONModel3D.StatisticalMechanics.ExternalField.Statement

/-! Changing the two site profiles adds the corresponding source to the
exponent. A small linear change at one site keeps the profiles admissible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang

variable {N : ℕ+} {β κ : ℝ} {Λ : Finset Site} {a e : Fin N} {w z A l : Profile N}

theorem continuous_component (x : ↥Λ) (j : Fin N) :
    Continuous fun η : Pattern N Λ => (η x).val j :=
  (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem abs_component_le (x : ↥Λ) (j : Fin N) (η : Pattern N Λ) : |(η x).val j| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere (η x))

theorem continuous_source (Λ : Finset Site) (w A : Profile N) : Continuous (source Λ w A) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_component x j)).sub
      (continuous_const.mul ((continuous_component x j).pow 2))

theorem continuous_action (β : ℝ) (Λ : Finset Site) (w A : Profile N) :
    Continuous (action β Λ w A) := by
  have hf (x : Site) : Continuous fun η : Pattern N Λ => field Λ 0 η x := by
    by_cases hx : x ∈ Λ
    · simp only [field, dite_eq_left hx]
      exact continuous_subtypeVal.comp (continuous_apply _)
    · simp only [field, dite_eq_right hx]
      exact continuous_const
  exact (continuous_const.mul (continuous_finsetSum _ fun b _ => (hf _).inner (hf _))).add
    (continuous_source Λ w A)

theorem source_add (Λ : Finset Site) (w z A l : Profile N) (η : Pattern N Λ) :
    source Λ (w + z) (A + l) η = source Λ w A η + source Λ z l η := by
  simp only [source, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

theorem source_smul (Λ : Finset Site) (s : ℝ) (z l : Profile N) (η : Pattern N Λ) :
    source Λ (s • z) (s • l) η = s * source Λ z l η := by
  simp only [source, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem action_add (β : ℝ) (Λ : Finset Site) (w z A l : Profile N) (η : Pattern N Λ) :
    action β Λ (w + z) (A + l) η = action β Λ w A η + source Λ z l η := by
  rw [action, action, source_add, add_assoc]

/-- A linear source of strength `t` at one site and component. -/
def bump (x : Site) (j : Fin N) (t : ℝ) : Profile N := fun y k => if y = x ∧ k = j then t else 0

theorem source_bump (x : ↥Λ) (j : Fin N) (t : ℝ) (η : Pattern N Λ) :
    source Λ (bump x.val j t) 0 η = t * (η x).val j := by
  simp only [source, bump, Pi.zero_apply, zero_mul, sub_zero]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right fun h => hy (Subtype.ext h.1), zero_mul]
  · simp

theorem action_bump (β : ℝ) (w A : Profile N) (x : ↥Λ) (j : Fin N) (t : ℝ) (η : Pattern N Λ) :
    action β Λ (w + bump x.val j t) A η = action β Λ w A η + t * (η x).val j := by
  rw [← source_bump x j t η, ← action_add, add_zero]

theorem admissible_bump (h : Admissible a e κ w A) (hκ : 0 < κ) (x : Site) {j : Fin N} (hj : j ≠ a)
    {t : ℝ} (ht : |t| ≤ κ/2) : Admissible a e (κ/2) (w + bump x j t) A := by
  refine ⟨fun y => ?_, h.axis_pin, h.pin_nonneg, fun y => ?_⟩
  · simp [bump, h.axis_field y, hj.symm]
  · have hb : -(κ/2) ≤ bump x j t y e := by
      unfold bump
      split_ifs
      · exact (abs_le.mp ht).1
      · linarith only [hκ]
    have hm := h.mass y
    rw [Pi.add_apply, Pi.add_apply]
    linarith only [hb, hm]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
