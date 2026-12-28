module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Replace the auxiliary spectral projection by the actual detector
in the internal estimate. The change in the kernel is a single
correction term evaluated at the central layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open Green

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {ρ K : ℝ} {M : Mode L R P ρ K}

private def envelope (ρ : ℝ) (i j : ℤ) :=
  exp (-ρ * (j-i).natAbs) + (if j.natAbs ≤ i.natAbs then 1 else 0)

private theorem from_origin (hρ : 0 ≤ ρ) (i j : ℤ) :
    envelope ρ 0 j ≤ 2 * envelope (ρ/2) i j := by
  unfold envelope
  rw [sub_zero]
  by_cases hj : j.natAbs ≤ i.natAbs
  · rw [ite_eq_left hj]
    have h₁ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hρ) (Nat.cast_nonneg (α := ℝ) j.natAbs))
    have h₂ : (if j.natAbs ≤ (0:ℤ).natAbs then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    refine (add_le_add h₁ h₂).trans ?_
    exact (by norm_num : (1:ℝ)+1 = 2*1).le.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (by norm_num))
  rw [ite_eq_right hj,ite_eq_right (by omega : ¬ j.natAbs ≤ (0:ℤ).natAbs),add_zero,add_zero]
  have hd : ((j-i).natAbs:ℝ) ≤ 2 * j.natAbs := by
    exact_mod_cast (show (j-i).natAbs ≤ 2*j.natAbs by omega)
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hd hρ]

/-- Remove the part of the source response already seen by the
actual detector at zero. The detector need only be calibrated on
the neutral vectors. -/
def row (M : Mode L R P ρ K) (D : H →L[ℝ] X) (i j : ℤ) :=
  M.row i j - (M.anchor.comp D).comp (M.row 0 j)

def cost (M : Mode L R P ρ K) (D : H →L[ℝ] X) :=
  modeCost ρ K + ‖M.anchor.comp D‖ * (2 * modeCost ρ K)

theorem cost_ge (M : Mode L R P ρ K) (D : H →L[ℝ] X) (hK : 0 ≤ K) : K ≤ cost M D := by
  have hm := modeCost_ge ρ hK
  exact hm.trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _)
    (mul_nonneg (by norm_num) (hK.trans hm))))

theorem row_bound (M : Mode L R P ρ K) (D : H →L[ℝ] X) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (i j : ℤ) : ‖row M D i j‖ ≤ cost M D *
      (exp (-(ρ/2) * (j-i).natAbs) + (if j.natAbs ≤ i.natAbs then 1 else 0)) := by
  have hc := hK.trans (modeCost_ge ρ hK)
  have h₁ : envelope ρ i j ≤ envelope (ρ/2) i j :=
    add_le_add_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (half_le_self hρ)) (Nat.cast_nonneg _))) _
  have h₂ : ‖M.row 0 j‖ ≤ modeCost ρ K * (2 * envelope (ρ/2) i j) :=
    (M.row_bound hK _ _).trans (mul_le_mul_of_nonneg_left (from_origin hρ _ _) hc)
  change ‖row M D i j‖ ≤ cost M D * envelope (ρ/2) i j
  rw [cost,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((M.row_bound hK _ _).trans
    (mul_le_mul_of_nonneg_left h₁ hc)) ?_)
  refine ((M.anchor.comp D).opNorm_comp_le _).trans ?_
  exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_eq (by ring)

theorem impulse (M : Mode L R P ρ K) (hD : ∀ x, D (M.anchor x) = x)
    (i j : ℤ) (u : H) :
    isolated j u i = M.anchor (D (isolated j u 0)) +
      ∑ k ∈ Icc (j-1) (j+1), row M D i k (equation L R k (neighbors (isolated j u) k)) := by
  simp only [row,_root_.sub_apply,ContinuousLinearMap.comp_apply,sum_sub_distrib,← map_sum]
  rw [M.impulse,M.impulse]
  have h := congrArg (fun v => M.anchor (D v)) (M.difference 0 j u)
  change M.anchor (D (_ + _)) = M.anchor (D (isolated j u 0)) at h
  rw [map_add,hD,map_add] at h
  rw [← h,← M.difference i j u]
  abel

/-- The full interior kernel for a detector which is an isomorphism
on the neutral subspace, in coordinates that normalize it there. -/
def localInverse (M : Mode L R P ρ K) (hD : ∀ x, D (M.anchor x) = x)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) : Green.Local (equation L R) D (ρ/2) (cost M D) where
  center _ := M.anchor
  row := row M D
  anchor _ := M.anchor_bound.trans (cost_ge M D hK)
  entry := row_bound M D hρ hK
  impulse := impulse M hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
