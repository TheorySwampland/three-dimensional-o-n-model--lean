module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedMoment
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Two finite windows of red arrows become independent at large separation.
The factorial inversion series for the joint atom is dominated by a product
of two summable series, uniformly in the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY
namespace Current

variable {β : ℝ} {B D : Type} [Fintype B] [Fintype D]

private def factor (β : ℝ) (r n : B → ℕ) : ℝ :=
  inverseKernel r n * ratePower (fun _ => β/2) (r+n)

private theorem summable_factor (hβ : 0 ≤ β) (r : B → ℕ) :
    Summable (fun n => ‖factor β r n‖) := by
  let A : B → ℝ := fun _ => β/2
  have he (n : B → ℕ) : ‖factor β r n‖ = weight A r * weight A n := by
    rw [factor,Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (ratePower_nonneg (fun _ => div_nonneg hβ zero_le_two) _)]
    exact abs_inverseKernel_mul A r n
  simp only [he]
  exact (summable_weight A).mul_left _

private theorem factor_sum (β : ℝ) (r n : B → ℕ) (s l : D → ℕ) :
    factor β (Sum.elim r s) (Sum.elim n l) = factor β r n * factor β s l := by
  simp only [factor,inverseKernel,ratePower,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
  exact mul_mul_mul_comm _ _ _ _

private def atomTerm (β : ℝ) (j : B ↪ LatticeArrow) (r n : B → ℕ) : ℝ :=
  factor β r n * (moment (plusState β) (word j (r+n))).re

private theorem atomTerm_sum (β : ℝ) (j : B ↪ LatticeArrow) (r : B → ℕ) :
    localMass .red β j r = ∑' n, atomTerm β j r n := by
  unfold localMass
  exact tsum_congr fun _ => (mul_assoc _ _ _).symm

private theorem summable_atomTerm (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (r : B → ℕ) :
    Summable (fun n => ‖atomTerm β j r n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (summable_factor hβ r)
  intro n
  rw [atomTerm,norm_mul,Real.norm_eq_abs (moment _ _).re]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_real_moment_le _ _)

private def jointTerm (β : ℝ) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (r : B → ℕ) (s : D → ℕ) (a : Site) (v : (B → ℕ) × (D → ℕ)) : ℝ :=
  (factor β r v.1 * factor β s v.2) *
    jointMoment β (word j (r + v.1)) (word k (s + v.2)) a

private theorem jointTerm_sum (β : ℝ) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (r : B → ℕ) (s : D → ℕ) (a : Site) (ha : Disjoint (move a (sites k)) (sites j)) :
    localMass .red β (joinArrow j k a ha) (Sum.elim r s) =
      ∑' v, jointTerm β j k r s a v := by
  rw [atomTerm_sum,← (Equiv.sumArrowEquivProdArrow B D ℕ).symm.tsum_eq]
  apply tsum_congr
  rintro ⟨n,l⟩
  have he : Sum.elim r s + Sum.elim n l = Sum.elim (r+n) (s+l) := by
    funext i
    cases i <;> rfl
  change atomTerm β _ (Sum.elim r s) (Sum.elim n l) = _
  rw [atomTerm,factor_sum,he,moment_joinArrow]
  rfl

private theorem tendsto_jointTerm_sum (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (k : D ↪ LatticeArrow) (r : B → ℕ) (s : D → ℕ) :
    Tendsto (fun a => ∑' v, jointTerm β j k r s a v) cofinite
      (𝓝 (localMass .red β j r * localMass .red β k s)) := by
  rw [atomTerm_sum,atomTerm_sum,tsum_mul_tsum_of_summable_norm
    (summable_atomTerm hβ j r) (summable_atomTerm hβ k s)]
  apply tendsto_tsum_of_dominated_convergence
    ((summable_factor hβ r).mul_norm (summable_factor hβ s))
  · intro v
    unfold jointTerm atomTerm
    rw [mul_mul_mul_comm (factor β r v.1)]
    exact (tendsto_jointMoment hβ (word j (r+v.1)) (word k (s+v.2))).const_mul _
  filter_upwards with a v
  rw [jointTerm,norm_mul,Real.norm_eq_abs (jointMoment _ _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_jointMoment_le _ _ _ _)

theorem observation_joinArrow (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (r : B → ℕ) (s : D → ℕ) (a : Site) (ha : Disjoint (move a (sites k)) (sites j)) :
    observation (joinArrow j k a ha) (Sum.elim r s) =
      observation j r ∩ (shiftCounts a ⁻¹' observation k s) := by
  ext m
  change sample (joinArrow j k a ha) m = Sum.elim r s ↔
    sample j m = r ∧ sample k (shiftCounts a m) = s
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i),funext fun l => congrFun h (.inr l)⟩
  · rintro ⟨h,h'⟩
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr l => exact congrFun h' l

theorem red_atom_mixing (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (k : D ↪ LatticeArrow) (r : B → ℕ) (s : D → ℕ) :
    Tendsto (fun a => (limitLaw .red hβ).toMeasure.real
      (observation j r ∩ (shiftCounts a ⁻¹' observation k s))) cofinite
      (𝓝 (localMass .red β j r * localMass .red β k s)) := by
  apply (tendsto_jointTerm_sum hβ j k r s).congr'
  filter_upwards [eventually_move_disjoint (sites k) (sites j)] with a ha
  rw [← observation_joinArrow j k r s a ha,limitLaw_probability,jointTerm_sum]

theorem eventually_red_atom_le (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow) :
    ∀ᶠ a in cofinite, ∀ (r : B → ℕ) (s : D → ℕ),
      (limitLaw .red hβ).toMeasure.real (observation j r ∩ (shiftCounts a ⁻¹' observation k s)) ≤
        weight (fun _ => β/2) r * weight (fun _ => β/2) s := by
  filter_upwards [eventually_move_disjoint (sites k) (sites j)] with a ha r s
  rw [← observation_joinArrow j k r s a ha,limitLaw_probability]
  refine (localMass_le .red hβ _ _).trans_eq ?_
  simp only [weight,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
