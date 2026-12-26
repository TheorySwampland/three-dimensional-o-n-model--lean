module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Definition
import Mathlib.Tactic

/-! Pointwise cutoff estimates and the support of a product of scalar cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

theorem χ_nonneg (K : ℝ) (W : Sample m ι) (i : ι) : 0 ≤ χ K W i :=
  le_min zero_le_one (le_max_left _ _)

theorem χ_le_one (K : ℝ) (W : Sample m ι) (i : ι) : χ K W i ≤ 1 := min_le_left _ _

theorem χ_pos_iff (hK : 0 < K) (W : Sample m ι) (i : ι) :
    0 < χ K W i ↔ maximum W i < K := by
  simp only [χ,lt_min_iff,one_pos,true_and,lt_max_iff,lt_self_iff_false,false_or,
    sub_pos,div_lt_iff₀ hK]
  exact mul_lt_mul_iff_of_pos_left two_pos

theorem χ_eq_one {W : Sample m ι} {i : ι} (hK : 0 < K) (h : maximum W i ≤ K/2) :
    χ K W i = 1 := by
  have ht : 2*maximum W i/K ≤ 1 := (div_le_one hK).mpr (by linarith only [h])
  exact min_eq_left ((by linarith only [ht] : 1 ≤ 2-2*maximum W i/K).trans (le_max_right _ _))

theorem χ_eq_zero {W : Sample m ι} {i : ι} (hK : 0 < K) (h : K ≤ maximum W i) :
    χ K W i = 0 :=
  le_antisymm (le_of_not_gt (fun hh => h.not_gt ((χ_pos_iff hK W i).mp hh))) (χ_nonneg _ _ _)

theorem continuous_χ (K : ℝ) (i : ι) : Continuous (fun W : Sample m ι => χ K W i) :=
  continuous_const.min (continuous_const.max
    (continuous_const.sub (((continuous_maximum i).const_mul _).div_const _)))

theorem weight_nonneg (K : ℝ) (S : Finset ι) (W : Sample m ι) : 0 ≤ weight K S W :=
  prod_nonneg (fun i _ => χ_nonneg K W i)

theorem weight_le_one (K : ℝ) (S : Finset ι) (W : Sample m ι) : weight K S W ≤ 1 :=
  prod_le_one₀ (fun i _ => χ_nonneg K W i) (fun i _ => χ_le_one K W i)

theorem continuous_weight (K : ℝ) (S : Finset ι) : Continuous (weight (m := m) K S) :=
  continuous_finsetProd _ fun i _ => continuous_χ K i

theorem weight_pos_iff (hK : 0 < K) (S : Finset ι) (W : Sample m ι) :
    0 < weight K S W ↔ ∀ i ∈ S, maximum W i < K := by
  constructor
  · intro h i hi
    by_contra! hn
    exact h.ne' (prod_eq_zero hi (χ_eq_zero hK hn))
  exact fun h => prod_pos (fun i hi => (χ_pos_iff hK W i).mpr (h i hi))

theorem weight_eq_one {S : Finset ι} {W : Sample m ι} (hK : 0 < K)
    (h : ∀ i ∈ S, maximum W i ≤ K/2) : weight K S W = 1 :=
  prod_eq_one fun i hi => χ_eq_one hK (h i hi)

theorem continuous_normalized (m : ℕ) (Δ K : ℝ) (S : Finset ι) :
    Continuous (normalized (m := m) Δ K S) :=
  (continuous_weight _ _).div_const _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
