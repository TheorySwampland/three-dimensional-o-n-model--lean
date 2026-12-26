module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Comparison
import Mathlib.Tactic

/-! An incidence relation is symmetric for each of the two types of site.
Consequently every single-side tail occurs at most twelve times in the
sum of incident blocks for that type, also when an edge is a loop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream Finset
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E)

theorem incidence (p : Bool) (i j : Side E) :
    j ∈ Spot.ends G (Spot.atSide G p i) ↔ i ∈ Spot.ends G (Spot.atSide G p j) := by
  cases p <;> simp [Spot.mem_ends,Spot.atSide,eq_comm]

theorem multiplicity (hd : Fill.Degree G) (p : Bool) {f : Side E → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i, ∑ j ∈ Spot.ends G (Spot.atSide G p i), f j) ≤ 12 * ∑ i, f i := by
  have he (i : Side E) : (∑ j ∈ Spot.ends G (Spot.atSide G p i), f j) =
      ∑ j, if i ∈ Spot.ends G (Spot.atSide G p j) then f j else 0 := by
    rw [← sum_filter]
    have hs : univ.filter (fun j => i ∈ Spot.ends G (Spot.atSide G p j)) =
        Spot.ends G (Spot.atSide G p i) := by
      ext j
      rw [mem_filter, and_iff_right (mem_univ _), incidence]
    rw [hs]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hc : ((Spot.ends G (Spot.atSide G p i)).card : ℝ) ≤ 12 := by
    exact_mod_cast Spot.ends_card hd (Spot.atSide G p i)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (hf i)

variable [Fintype V] (u : E → ℝ) {s B : ℝ} {ν : Measure (Snapshot N V E)}

theorem split_sum (hd : Fill.Degree G) (hs : 0 < s) (B : ℝ) (p : Bool)
    (x : Snapshot N V E) :
    (∑ i, Spot.tail G u s (B/4) (Spot.atSide G p i) x) ≤
      144 * ∑ i, Count.tail G u s (B/48) x i := by
  refine (sum_le_sum fun i _ => split G u hd hs B (Spot.atSide G p i) x).trans ?_
  rw [← mul_sum, show (144:ℝ) = 12*12 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left (multiplicity G hd p (Count.nonneg_tail G u hs _ x))
    (by norm_num)

theorem integral_blocks (hd : Fill.Degree G) (hs : 0 < s)
    (hi : Integrable (fun x => ∑ i, Count.tail G u s (B/48) x i) ν) (p : Bool) :
    (∑ i, ∫ x, Spot.tail G u s (B/4) (Spot.atSide G p i) x ∂ν) ≤
      144 * ∫ x, ∑ i, Count.tail G u s (B/48) x i ∂ν := by
  have hu (i) (_ : i ∈ univ) := integrable_relaxed G u hd hs hi (Spot.atSide G p i)
  rw [← integral_finsetSum _ hu,← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ hu) (hi.const_mul _) (split_sum G u hd hs B p)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end
