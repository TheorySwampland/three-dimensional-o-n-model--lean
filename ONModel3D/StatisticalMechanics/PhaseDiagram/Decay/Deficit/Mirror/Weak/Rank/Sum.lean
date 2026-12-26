module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Grid

/-! Sum the weak contributions over their grids. The ordinary position estimate is used once, on the box numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset
open Price (mem_coarse)
open Price renaming coarse → cutTo
open Resample (grids slice)
open Box (span height grid)

variable {B f n g W R k K M : ℕ} {A : Layout B f} {ε b s X : ℝ}
  {r : Fin n → Fin B} {D : Finset (Tag f n)} {ξ : Tag f n → Site}

open MeasureTheory
open Cumulant.Count (rows offset)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {C P : ℝ}

def Counting (C : ℝ) : Prop :=
  ∀ {B f n g W R M : ℕ} {A : Layout B f} {s : ℝ} (_ : Rough.Scales g W R s)
    (D : Finset (Tag f n)), 1 ≤ M → #D ≤ M →
    ∑ ξ ∈ grids A R W D, price (R/W) (restrict D ξ) ≤
      (C*M)^(6 * #D) * (R/W:ℝ)^(3 * #D)

theorem counting : ∃ C ≥ (1:ℝ), Counting C := by
  obtain ⟨C,hc,hs⟩ := Price.table_sum alpha_pos.le alpha_lt (by norm_num : (1:ℝ) ≤ 3)
  refine ⟨C,hc,fun {B f n g W R M A s} h D hm hd => ?_⟩
  have hh := hs M hm _ h.ratio ↥D (by rwa [Fintype.card_coe]) (Cumulant.Count.rows (normal ↥D))
    (offset (normal ↥D) 0) 0 ((grids A R W D).image (restrict D)) fun x hx a c => by
      obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp hx
      exact bounded h hξ a c
  rw [sum_image restrict_inj,Fintype.card_coe] at hh
  exact hh

theorem crowded (h : A.Good g W R k K ε b) (hs : Rough.Scales g W R s)
    (h₂ : 2 ≤ close (R/W)) (hy : 4 * close (R/W) < far (R/W))
    (he : Few #(D ∩ A.except n) #D) (hm : 1 ≤ M) (hd : #D ≤ M)
    (hc : Counting C) (hp : 0 ≤ P)
    (hf : ∀ ξ ∈ grids A R W D, |slice A i j ν R K W r D ξ| *
      bonus (R/W) ^ #(sets A (R/W) D ξ) ≤ P ^ #D) :
    |A.crowded i j ν R K W r D baseExponent (10^9)| * chargePower (R/W) ^ #D ≤
      (C*M)^(6 * #D) * (R/W:ℝ)^(3 * #D) * P^#D := by
  have hw : 0 ≤ chargePower (R/W) := by unfold chargePower; positivity
  rw [Resample.crowded_sum h hs.w_one]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hw _)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (hc (A := A) hs D hm hd) (pow_nonneg hp _)))
  rw [sum_mul,sum_mul]
  refine (sum_le_sum fun ξ hξ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun ξ _ _ => mul_nonneg (price_pos _ _).le (pow_nonneg hp _))
  obtain ⟨hξ,hh⟩ := mem_filter.mp hξ
  refine (mul_le_mul_of_nonneg_left (grid_price hs h₂ hy hξ he hh) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf ξ hξ) (price_pos _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
