module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Exact
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use a fixed translation radius on the separated word and clip it
at one eighth of the actual distance on the reference pair. Both
tables have the same lattice holes and outer box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical

def wordRadius (a : Spacing) (h : ℝ) := ⌊h/a.val⌋₊
def pairRadius (a : Spacing) (h : ℝ) (x : Fin 2 → Site) :=
  min (wordRadius a h) ⌊dist (x 1) (x 0)/8⌋₊
def horizon (a : Spacing) (s : ℝ) := 8 * ⌈4/(a.val*s^2)⌉₊

structure Sizes (a : Spacing) (s h : ℝ) (m : ℕ) : Prop where
  positive : 0 < s
  small : s ≤ 1/256
  fixed : s ≤ h
  unit : h ≤ 1
  cells : 8 ≤ m
  low : s^2 / 4 < a.val * m
  high : a.val * m ≤ s^2

namespace Sizes

variable {a : Spacing} {s h : ℝ} {n m : ℕ} (p : Sizes a s h m)
include p

theorem pos : 0 < horizon a s := by
  have hs := p.positive
  have ha : 0 < a.val := a.property
  exact Nat.mul_pos (by norm_num) (Nat.ceil_pos.mpr (by positivity))

theorem horizon_bounds :
    32 / s^2 ≤ a.val * horizon a s ∧ a.val * horizon a s ≤ 40 / s^2 := by
  have ha : 0 < a.val := a.property
  have hs := p.positive
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := p.cells; omega)
  have hu := (le_mul_of_one_le_right ha.le hm).trans p.high
  have hv : s^2 ≤ 1 := pow_le_one₀ hs.le (by linarith only [p.small])
  have hx := (mul_le_of_le_one_right ha.le hv).trans (hu.trans hv)
  have hl := (div_le_iff₀ (mul_pos ha (sq_pos_of_pos hs))).mp
    (Nat.le_ceil (4/(a.val*s^2)))
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4/(a.val*s^2))
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hh
  rw [horizon,Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hh,hx]

theorem center {y : Site} (hy : a.val * ‖y‖ < 3/s) : y ∈ box (horizon a s / 4) := by
  have ha : 0 < a.val := a.property
  have hs := p.positive
  rw [mem_box_norm,horizon]
  refine le_trans ?_ (Nat.cast_le.mpr (show ⌈4/(a.val*s^2)⌉₊ ≤
    8 * ⌈4/(a.val*s^2)⌉₊ / 4 by omega))
  refine le_trans ?_ (Nat.le_ceil _)
  rw [le_div_iff₀ (by positivity)]
  rw [lt_div_iff₀ hs] at hy
  linarith only [mul_lt_mul_of_pos_right hy hs,p.small]

theorem room : a.val * ((2*m+2 : ℕ):ℝ) ≤ s / 64 := by
  have ha : 0 < a.val := a.property
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := p.cells; omega)
  have hu := le_mul_of_one_le_right ha.le hm
  push_cast
  linarith only [hu,p.high,mul_le_mul_of_nonneg_right p.small p.positive.le]

theorem word_room : 2*m+2 ≤ wordRadius a h := by
  apply Nat.le_floor
  rw [le_div_iff₀' a.property]
  exact p.room.trans (by linarith only [p.fixed,p.positive])

theorem word_bounds : h/2 ≤ a.val * wordRadius a h ∧ a.val * wordRadius a h ≤ h := by
  have ha : 0 < a.val := a.property
  have hm : 1 ≤ h/a.val :=
    (Nat.one_le_floor_iff _).mp ((by omega : 1 ≤ 2*m+2).trans p.word_room)
  have hl := Nat.div_two_lt_floor hm
  rw [div_right_comm,div_lt_iff₀' ha] at hl
  exact ⟨hl.le,(le_div_iff₀' ha).mp (Nat.floor_le (zero_le_one.trans hm))⟩

theorem outer : 8 * wordRadius a h ≤ horizon a s := by
  have ha : 0 < a.val := a.property
  have hv : s^2 ≤ 1 := pow_le_one₀ p.positive.le (by linarith only [p.small])
  have hs := p.positive
  have h' := (le_div_iff₀ (by positivity : 0 < s^2)).mpr
    (show 8 * s^2 ≤ 32 by linarith only [hv])
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_left _ ha
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [p.word_bounds.2,p.unit,h'.trans p.horizon_bounds.1]

theorem word {x : Fin n → Site} (hc : ∀ i, a.val * ‖x i‖ < 3/s)
    (hd : ∀ i j, i ≠ j → 8*h < a.val * dist (x i) (x j)) :
    Layout m (wordRadius a h) (horizon a s) x := by
  have hm := p.cells
  refine ⟨by omega,p.word_room,by have := p.word_room; omega,p.outer,
    fun i => p.center (hc i),fun i j hij => ?_⟩
  apply lt_of_mul_lt_mul_left _ a.property.le
  linarith only [p.word_bounds.2,hd i j hij,p.positive,p.fixed]

variable {x : Fin 2 → Site}

theorem pair_room (hd : s/4 < a.val * dist (x 1) (x 0)) :
    2*m+2 ≤ pairRadius a h x := by
  refine le_min p.word_room (Nat.le_floor ?_)
  apply le_of_mul_le_mul_left _ a.property
  linarith only [hd,p.room,p.positive]

theorem pair_bounds (hd : s/4 < a.val * dist (x 1) (x 0)) :
    min (h/2) (a.val * dist (x 1) (x 0) / 16) ≤ a.val * pairRadius a h x ∧
    a.val * pairRadius a h x ≤ h := by
  have ha : 0 < a.val := a.property
  have h₀ := (p.pair_room hd).trans (min_le_right _ _)
  have hl := Nat.div_two_lt_floor ((Nat.one_le_floor_iff _).mp
    ((by omega : 1 ≤ 2*m+2).trans h₀))
  rw [pairRadius,Nat.cast_min,mul_min_of_nonneg _ _ ha.le]
  exact ⟨min_le_min p.word_bounds.1 (by linarith only [mul_lt_mul_of_pos_left hl ha]),
    (min_le_left _ _).trans p.word_bounds.2⟩

theorem pair (hc : ∀ i, a.val * ‖x i‖ < 3/s)
    (hd : s/4 < a.val * dist (x 1) (x 0)) :
    Layout m (pairRadius a h x) (horizon a s) x := by
  have hm := p.cells
  have hr := p.pair_room hd
  refine ⟨by omega,hr,by omega,(Nat.mul_le_mul_left 8 (min_le_left ..)).trans p.outer,
    fun i => p.center (hc i),?_⟩
  have hs := p.positive
  have hi : 0 < dist (x 1) (x 0) := pos_of_mul_pos_right
    ((by positivity : 0 < s/4).trans hd) a.property.le
  have hl : (pairRadius a h x : ℝ) ≤ dist (x 1) (x 0) / 8 :=
    (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (by positivity))
  have h : 4*(pairRadius a h x : ℝ) < dist (x 1) (x 0) := by linarith only [hi,hl]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h.trans_eq (dist_comm ..)
  · exact h
  · exact (hij rfl).elim

end Sizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
