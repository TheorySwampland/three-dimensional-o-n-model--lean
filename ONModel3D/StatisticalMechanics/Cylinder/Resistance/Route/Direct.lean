module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Step
import Mathlib.Tactic

/-! Retain the terms that meet the external field directly. The one-site
change in the mass is paid only once, even when both legs start there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign

variable {I : Type} [Fintype I] [DecidableEq I]
    {A : I → I → ℝ} {c x : I → ℝ} {B : ℝ}

private theorem first_at (d : Data A c B) (hx : 0 ≤ x) (i : I) :
    c i * x i ^ 2 * mass A c (visit i 0 x) ≤ first A c i x := by
  have h : (1 - 0) * c i * x i ^ 2 * mass A c (visit i 0 x) ≤ first A c i x := by
    rw [first_eq d.symm i]
    refine sweep_lower ((continuous_const.mul continuous_mass).add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_first k)))
      (mass_cone d.edge d.source) (d.source i) ?_ i le_rfl zero_le_one hx
      (visit_nonneg i le_rfl hx) (visit_le i zero_le_one hx) (by simp [visit])
    intro z _
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
      mul_nonneg (d.edge i k) (first_nonneg d.symm d.edge d.source k z))
  simpa only [sub_zero, one_mul] using h

private theorem entry_at (d : Data A c B) (hx : 0 ≤ x) (i : I) :
    (c i ^ 2 * x i ^ 4 / 8) * mass A c (visit i 0 x) ≤ entry A c i i x := by
  let t : ℝ := 1/2
  have ht : 0 ≤ t := by norm_num [t]
  have hu : t ≤ 1 := by norm_num [t]
  have h₁ := first_at d (visit_nonneg i ht hx) i
  rw [show visit i 0 (visit i t x) = visit i 0 x by simp [visit],
    show visit i t x i = t * x i by simp [visit]] at h₁
  have h₂ : (1-t) * c i * x i ^ 2 * first A c i (visit i t x) ≤ entry A c i i x := by
    rw [entry_eq d.symm i i]
    refine sweep_lower ((continuous_const.mul (continuous_first i)).add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_entry k i)))
      (first_cone d.symm d.edge d.source i) (d.source i) ?_ i ht hu hx
      (visit_nonneg i ht hx) (visit_le i hu hx) (by simp [visit])
    intro z _
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
      mul_nonneg (d.edge i k) (entry_nonneg d.symm d.edge d.source k i z))
  refine le_trans ?_ h₂
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (d.source i)) (sq_nonneg _)))
  unfold t
  ring

private theorem mass_at (d : Data A c B) (hx : 0 ≤ x) (hx' : x ≤ 1) (i : I) :
    Real.exp (-B) * mass A c x ≤ mass A c (visit i 0 x) := by
  have hu (k) : x k ≤ 3 := (show x k ≤ 1 from hx' k).trans (by norm_num)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact d.bound.single d.symm hx hu (visit_nonneg i le_rfl hx)
    (fun k => (visit_le i zero_le_one hx k).trans (hu k)) i
    (fun k hk => by simp [visit, hk])

theorem first_lower (d : Data A c B) (hx : 0 ≤ x) (hx' : x ≤ 1) (i : I) :
    Real.exp (-B) * c i * x i ^ 2 ≤ m A c x i := by
  rw [m, le_div_iff₀ (mass_pos x)]
  refine le_trans ?_ (first_at d hx i)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (mass_at d hx hx' i)
    (mul_nonneg (d.source i) (sq_nonneg _)))

theorem entry_lower (d : Data A c B) (hx : 0 ≤ x) (hx' : x ≤ 1) (i : I) :
    Real.exp (-B) / 8 * c i ^ 2 * x i ^ 4 ≤ M A c x i i := by
  rw [M, le_div_iff₀ (mass_pos x)]
  refine le_trans ?_ (entry_at d hx i)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mass_at d hx hx' i) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
