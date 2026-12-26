module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Step.Definition
import Mathlib.Tactic.FieldSimp

/-! Orient the negative leg of the mark on the first copy. One term
then has negative excess. The other contains a neutral group whose
removal leaves the marked positive leg on the second copy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Collision.Ring (Stack)
open Replica.Free (Legs swap)

theorem marked_split_at (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (X Y : Legs) (w : Site) :
    markedAt S ν z n Γ B P N X Y w =
      foldedAt S ν z n Γ B P N (swap X ++ [(false,w)]) (swap Y ++ [(true,w)]) +
      foldedAt S ν z n Γ B P N ((false,w)::X) (Y ++ [(true,w)]) := by
  have tail (c : Bool) (U : Legs) : ((c,w)::U).Perm (U ++ [(c,w)]) :=
    show ([(c,w)] ++ U).Perm _ from List.perm_append_comm
  rw [markedAt, Fintype.sum_bool, ← folded_swap_at S ν z n Γ B P N ((true,w)::X) _]
  exact congrArg₂ (· + ·)
    (folded_perm_at S ν z n Γ B P N (tail false (swap X)) (tail true (swap Y)))
    (folded_perm_at S ν z n Γ B P N (List.Perm.refl _) (tail true Y))

theorem marked_split (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (X Y : Legs) (w : Site) :
    marked S ν z n Δ B P N X Y w =
      folded S ν z n Δ B P N (swap X ++ [(false,w)]) (swap Y ++ [(true,w)]) +
      folded S ν z n Δ B P N ((false,w)::X) (Y ++ [(true,w)]) :=
  marked_split_at S ν z n (Ring.homogeneous Δ) B P N X Y w

/-- The two errors share the inner normalization t. The shell weight
contributes at most a factor of sixteen after the division by k. -/
theorem mark_bound {a b s c t k r p e : ℝ} (ht : 0 < t) (hr : 0 < r) (hk : 0 < k)
    (hkr : r / k ≤ 16) (ha : |a| ≤ p * e * t) (hb : |b - s * c| ≤ p * e * t) :
    |(a + b) / t / k - c / t / k * s| ≤ 32 * p * (e / r) := by
  have he : 0 ≤ p * e := nonneg_of_mul_nonneg_left ((abs_nonneg a).trans ha) ht
  calc
    _ = |(a + (b - s * c)) / t / k| := by congr 1; ring
    _ = |a + (b - s * c)| / t / k := by rw [abs_div, abs_div, abs_of_pos ht, abs_of_pos hk]
    _ ≤ (p * e * t + p * e * t) / t / k :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add ha hb)) ht.le) hk.le
    _ = 2 * (p * e / r) * (r / k) := by field_simp; ring
    _ ≤ 2 * (p * e / r) * 16 :=
      mul_le_mul_of_nonneg_left hkr (mul_nonneg zero_le_two (div_nonneg he hr.le))
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
