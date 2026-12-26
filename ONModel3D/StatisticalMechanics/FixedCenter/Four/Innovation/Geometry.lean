module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Definition
import Mathlib.Tactic

/-! A unit move in the chosen mesh direction changes every path position by
at most one and leaves the predictable endpoint unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

open Finset
variable {ι : Type} [DecidableEq ι] {m : ℕ} {Δ L B : ℝ}

def travel (rev : Bool) (j : Fin m) (k : ℕ) :=
  ∑ l, before k l * (if rev then bridge j l else impulse j l)

theorem travel_node (rev : Bool) (j : Fin m) : travel rev j (node rev j) = 0 := by
  cases rev
  · exact impulse_inner j le_rfl
  exact bridge_inner j le_rfl

theorem travel_bounds (rev : Bool) (j : Fin m) (k : ℕ) :
    0 ≤ travel rev j k ∧ travel rev j k ≤ 1 := by
  cases rev
  · have he : travel false j k = before k j := by simp [travel,impulse]
    rw [he,before]
    split <;> simp
  by_cases hk : j.val+1 ≤ k
  · rw [show travel true j k = 0 from bridge_inner j hk]
    simp
  have hj : k ≤ j.val := by omega
  have he : travel true j k = k/(j.val+1:ℝ) := by
    have h₀ : (∑ l : Fin m, before k l * before j.val l) = k := by
      simpa only [mul_comm] using before_inner (hj.trans j.isLt.le) hj
    have h₁ : (∑ l : Fin m, before k l * before (j.val+1) l) = k := by
      simpa only [mul_comm] using before_inner (hj.trans j.isLt.le) (hj.trans (Nat.le_succ _))
    simp only [travel,↓reduceIte,bridge,mul_sub,sum_sub_distrib,
      mul_left_comm (before k _) ((j.val:ℝ)/(j.val+1:ℝ)),← Finset.mul_sum,h₀,h₁]
    field_simp
    ring
  rw [he]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right one_pos.le))⟩

theorem X_shift (rev : Bool) (j : Fin m) (i : ι) (r : ℝ) (W : Sample m ι) (k : ℕ) (l : ι) :
    X (shift rev j i r W) k l = X W k l + if l = i then r * travel rev j k else 0 := by
  rw [X_apply, X_apply]
  simp only [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,direction,sum_add_distrib]
  by_cases he : l = i
  · simp only [he,↓reduceIte,← Finset.mul_sum,travel,before,ite_mul,one_mul,zero_mul,sum_filter]
  simp [he]

theorem X_shift_node (rev : Bool) (j : Fin m) (i : ι) (r : ℝ) (W : Sample m ι) :
    X (shift rev j i r W) (node rev j) = X W (node rev j) := by
  ext l
  simp [X_shift,travel_node]

theorem X_shift_other (rev : Bool) (j : Fin m) {i l : ι} (hi : l ≠ i) (r : ℝ) (W : Sample m ι)
    (k : ℕ) : X (shift rev j i r W) k l = X W k l := by simp [X_shift,hi]

theorem abs_X_shift (rev : Bool) (j : Fin m) (i : ι) (r : ℝ) (W : Sample m ι) (k : ℕ) (l : ι) :
    |X (shift rev j i r W) k l - X W k l| ≤ |r| := by
  rw [X_shift,add_sub_cancel_left]
  split
  · rw [abs_mul,abs_of_nonneg (travel_bounds rev j k).1]
    exact mul_le_of_le_one_right (abs_nonneg r) (travel_bounds rev j k).2
  rw [abs_zero]
  exact abs_nonneg _

theorem abs_maximum_shift (rev : Bool) (j : Fin m) (i : ι) (r : ℝ) (W : Sample m ι) (l : ι) :
    |maximum (shift rev j i r W) l - maximum W l| ≤ |r| := by
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty
    (fun k : Fin (m+1) => |X W k.val l|)
  obtain ⟨k',_,hk'⟩ := exists_mem_eq_sup' univ_nonempty
    (fun k : Fin (m+1) => |X (shift rev j i r W) k.val l|)
  change maximum W l = _ at hk
  change maximum (shift rev j i r W) l = _ at hk'
  have h (k : Fin (m+1)) :=
    abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (abs_X_shift rev j i r W k.val l))
  apply abs_le.mpr
  constructor
  · linarith only [hk,(h k).1,abs_X_le (shift rev j i r W) l (Nat.le_of_lt_succ k.isLt)]
  linarith only [hk',(h k').2,abs_X_le W l (Nat.le_of_lt_succ k'.isLt)]

theorem dot_direction [Fintype ι] (rev : Bool) (j : Fin m) (i : ι) (W : Sample m ι) :
    (∑ l, ∑ k, direction rev j i l k * W l k) = innovation rev j W i := by
  simp only [direction,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  cases rev
  · exact congrFun (congrFun (row_impulse j) W) i
  exact congrFun (congrFun (row_bridge j) W) i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
