module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Marks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Distances to the two sets of slow intervals govern the two
retreats separately. The time buffer depends on the period, accuracy
and speed margin but not on the number of periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Geometry.Pulse.Short Set

variable {L ε η T B m : ℝ} {i : Rails 2 L} {J n : ℕ} {r : ℤ}

structure Schedule (T η B : ℝ) (r : ℤ) (J : ℕ) : Prop where
  period : 0 < T
  fraction : 0 < η
  slow : η ≤ 1
  factor : (2 : ℝ)^r ≤ Real.sqrt η
  length : 0 < B
  reserve : ∀ j ≤ J, 2 * T + 3 * (Layer.span j / η) + Layer.span j ≤ B

theorem span_succ (n : ℕ) : Layer.span (n + 1) = 2 * Layer.span n := by
  rw [Layer.span, Layer.span, pow_succ]
  ring

theorem span_square (n : ℕ) : Layer.span n ^ 2 = 2 * height n := by
  rw [Layer.span, height, mul_pow, pow_right_comm]
  norm_num
  ring

theorem slope_ratio (n : ℕ) : height n / Layer.span n = 2 ^ n := by
  rw [div_eq_iff (Layer.span_pos n).ne', height, Layer.span, show (4 : ℝ) = 2 ^ 2 by norm_num,
    ← pow_mul, mul_comm 2 n, pow_mul]
  ring

namespace Schedule

theorem choose (hT : 0 < T) (he : 0 < η) (he' : η ≤ 1)
    (hr : (2 : ℝ)^r ≤ Real.sqrt η) (J : ℕ) : ∃ B : ℝ, Schedule T η B r J := by
  have h := Layer.span_pos J
  refine ⟨2 * T + 3 * (Layer.span J / η) + Layer.span J,
    hT, he, he', hr, by positivity, fun j hj => ?_⟩
  have hs : Layer.span j ≤ Layer.span J :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hj) two_pos.le
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hs he.le) (by norm_num))) hs

variable (s : Schedule T η B r J)

theorem width_pos (r : ℤ) (n : ℕ) : 0 < Layer.width r n :=
  mul_pos (by positivity) (Layer.span_pos n)

include s in
theorem narrow (n : ℕ) : Layer.width r n ≤ Layer.span n := by
  have ht : (2 : ℝ)^r ≤ 1 := s.factor.trans (by simpa using Real.sqrt_le_sqrt s.slow)
  exact mul_le_of_le_one_left (Layer.span_pos n).le ht

include s in
theorem high (n : ℕ) : Layer.width r n ≤ height n := by
  have hs := (one_le_pow₀ one_le_two (n := n) : (1 : ℝ) ≤ 2 ^ n)
  rw [← slope_ratio, le_div_iff₀ (Layer.span_pos n), one_mul] at hs
  exact (s.narrow n).trans hs

include s in
theorem square (n : ℕ) : Layer.width r n ^ 2 ≤ 2 * η * height n := by
  have hu := pow_le_pow_left₀ (by positivity) s.factor 2
  rw [Real.sq_sqrt s.fraction.le] at hu
  rw [Layer.width, mul_pow, span_square]
  linarith only [mul_le_mul_of_nonneg_right hu (height_pos n).le]

end Schedule

namespace Marks

variable (z : Marks L T ε) (hB : 0 < B)

def paid (z : Marks L T ε) (hB : 0 < B) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, (z.shift hB j).val x

theorem paid_succ (n : ℕ) (x : ℝ) :
    z.paid hB (n + 1) x = z.paid hB n x + (z.shift hB n).val x :=
  Finset.sum_range_succ _ _

theorem paid_nonneg (n : ℕ) (x : ℝ) : 0 ≤ z.paid hB n x :=
  Finset.sum_nonneg fun j _ => (z.shift hB j).nonneg x

theorem paid_lip (n : ℕ) (x y : ℝ) :
    |z.paid hB n x - z.paid hB n y| ≤ 2 ^ n * |x - y| := by
  induction n with
  | zero => simp [paid]
  | succ n ih =>
    rw [paid_succ, paid_succ, add_sub_add_comm, pow_succ]
    have h := z.shift_lip hB n x y
    rw [slope_ratio] at h
    refine (abs_add_le _ _).trans ?_
    linarith only [ih, h]

end Marks

/-- Physical geometry of a repeated profile. Away from the slow
intervals on both sides a pair of disjoint fast subintervals supplies
the additional quadratic gap. -/
structure Repeated (i : Rails 2 L) (T ε η m : ℝ) where
  tracks : Tracks i η m
  top : Marks L T ε
  bottom : Marks L T ε
  shift_top : ∀ p, |tracks.top.coord p - p| ≤ T
  shift_bottom : ∀ p, |tracks.bottom.coord p - p| ≤ T
  upper : ∀ x, |i.g x| ≤ 4 * T ^ 2
  lower : ∀ x, |i.k x - 2| ≤ 4 * T ^ 2
  far : ∀ D : ℝ, 0 < D → ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
    D < top.distance x → D < bottom.distance y →
    D ^ 2 ≤ i.k y - i.g x + (x - y) ^ 2 / 2

namespace Repeated

variable (p : Repeated i T ε η m)

def swap : Repeated i.swap T ε η m where
  tracks := p.tracks.swap
  top := p.bottom
  bottom := p.top
  shift_top := p.shift_bottom
  shift_bottom := p.shift_top
  upper x := by
    change |2 - i.k x| ≤ _
    rw [abs_sub_comm]
    exact p.lower x
  lower x := by
    change |2 - i.g x - 2| ≤ _
    rw [sub_right_comm, sub_self, zero_sub, abs_neg]
    exact p.upper x
  far D hD x hx y hy hr hs := by
    change D ^ 2 ≤ (2 - i.g y) - (2 - i.k x) + _
    rw [sub_sub_sub_cancel_left, sub_sq_comm]
    exact p.far D hD y hy x hx hs hr

def move (hB : 0 < B) (n : ℕ) : Drop L :=
  ⟨p.top.shift hB n, p.bottom.shift hB n⟩

variable {u : Pair L} (q : Repeated u.val T ε η m) (hB : 0 < B)

theorem run (n : ℕ) (x : ℝ) :
    u.val.g x - (Drop.run u (q.move hB) n).val.g x = q.top.paid hB n x ∧
      (Drop.run u (q.move hB) n).val.k x - u.val.k x = q.bottom.paid hB n x := by
  induction n with
  | zero => simp [Drop.run, Marks.paid]
  | succ n ih =>
    rw [Drop.run, Drop.upper_growth, Drop.lower_growth, Marks.paid_succ, Marks.paid_succ]
    change _ - (_ - (q.top.shift hB n).val x) = _ ∧ _ + (q.bottom.shift hB n).val x - _ = _
    constructor <;> linarith only [ih.1, ih.2]

end Repeated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
