module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Basic
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! An even subdivision of the facet interval. The zero plane is
an interface at every resolution and no midpoint lies on it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

variable {n : ℕ}

def tick (i : Fin (2*n)) : ℝ := ((i.val:ℝ) + 1/2) / n - 1

def gap (n : ℕ) : ℝ := 1/(2*(n:ℝ))

theorem gap_pos (hn : 0 < n) : 0 < gap n := by unfold gap; positivity

theorem gap_le (hn : 0 < n) : gap n ≤ 1 := by
  rw [gap,div_le_one (by positivity)]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith

theorem tick_abs (i : Fin (2*n)) : |tick i| ≤ 1-gap n := by
  have hn : 0 < n := by have := i.isLt; omega
  have hu : (i.val:ℝ)+1 ≤ 2*n := by exact_mod_cast i.isLt
  have hl : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  rw [abs_le,tick,gap]
  constructor <;> field_simp <;> linarith

theorem tick_ne (i : Fin (2*n)) : tick i ≠ 0 := by
  have hn : 0 < n := by have := i.isLt; omega
  by_cases h : i.val < n
  · have hu : (i.val:ℝ)+1 ≤ n := by exact_mod_cast h
    exact ne_of_lt (by rw [tick,sub_neg,div_lt_iff₀ (by positivity)]; linarith)
  have hl : (n:ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt h
  exact ne_of_gt (by rw [tick,sub_pos,lt_div_iff₀ (by positivity)]; linarith)

theorem tick_rev (i : Fin (2*n)) : tick i.rev = -tick i := by
  have hn : 0 < n := by have := i.isLt; omega
  have he : (i.val:ℝ) + i.rev.val + 1 = 2*n := by
    exact_mod_cast (show i.val + i.rev.val + 1 = 2*n by rw [Fin.val_rev]; omega)
  rw [tick,tick]
  field_simp
  linarith

theorem tick_gap {i j : Fin (2*n)} (h : i ≠ j) : gap n ≤ |tick i - tick j| := by
  have hn : 0 < n := by have := i.isLt; omega
  rcases lt_or_gt_of_ne h with h|h
  · have hu : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    refine le_trans ?_ (neg_le_abs _)
    rw [tick,tick,gap]
    field_simp
    linarith
  · have hu : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    rw [tick,tick,gap]
    field_simp
    linarith

theorem tick_near (hn : 0 < n) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ i : Fin (2*n), |x - tick i| ≤ gap n := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  let q := (x+1)*n
  have hq : 0 ≤ q := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let i := min ⌊q⌋₊ (2*n-1)
  have hi : i < 2*n := by dsimp [i]; omega
  have hl : (i:ℝ) ≤ q := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hq)
  have hu : q ≤ (i:ℝ)+1 := by
    by_cases h : ⌊q⌋₊ ≤ 2*n-1
    · rw [show i = _ from min_eq_left h]
      exact (Nat.lt_floor_add_one q).le
    rw [show i = _ from min_eq_right (le_of_not_ge h)]
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine ⟨⟨i,hi⟩,?_⟩
  change |x - ((i+1/2)/n - 1)| ≤ gap n
  unfold q at hl hu
  rw [abs_le,gap]
  constructor <;> field_simp <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
