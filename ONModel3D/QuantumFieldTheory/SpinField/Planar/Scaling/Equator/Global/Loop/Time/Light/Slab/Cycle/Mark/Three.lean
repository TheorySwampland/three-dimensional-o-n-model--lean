module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Basic
import Mathlib.Data.List.OfFn

/-! # Three marked sites and intervening powers around a cycle -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle

section Monoid

variable {n : ℕ} {R : Type*} [Monoid R]

/-- A segment with its only possible insertion at its start is an insertion followed by a power. -/
theorem segment_marked (K : R) (X : ZMod n → R) (a : ZMod n) {l : ℕ} (hl : 0 < l)
    (hX : ∀ j : ℕ, 0 < j → j < l → X (a+j) = 1) :
    segment (fun t => X t*K) a l = X a * K^l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have htail : segment (fun t => X t*K) (a+1) k = K^k := by
    refine segment_eq_pow _ _ _ _ fun j hj => ?_
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, hX (1+j) (by omega) (by omega), one_mul]
  have hone : segment (fun t => X t*K) a 1 = X a*K := by
    simp [segment, List.ofFn_succ]
  rw [Nat.succ_eq_add_one, Nat.add_comm k 1, segment_add, hone, Nat.cast_one, htail, pow_add, pow_one, mul_assoc]

/-- Marks at zero, `p`, and `p+q` split the ordered period into three inserted powers. -/
theorem word_three [NeZero n] (K : R) (X : ZMod n → R) {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hlen : p+q+r = n)
    (hX : ∀ t : ZMod n, t ≠ 0 → t ≠ (p : ZMod n) → t ≠ ((p+q : ℕ) : ZMod n) → X t = 1) :
    word (fun t => X t*K) =
      X 0*K^p * X (p : ZMod n)*K^q * X ((p+q : ℕ) : ZMod n)*K^r := by
  have hpN : p < n := by omega
  have hpqN : p+q < n := by omega
  have hclean {k : ℕ} (hk : k < n) (hk₀ : k ≠ 0) (hkp : k ≠ p) (hkpq : k ≠ p+q) :
      X (k : ZMod n) = 1 := by
    refine hX _ (fun h => hk₀ ?_) (fun h => hkp ?_) (fun h => hkpq ?_)
    · simpa only [ZMod.val_natCast_of_lt hk, ZMod.val_zero] using congrArg ZMod.val h
    · simpa only [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hpN] using congrArg ZMod.val h
    · simpa only [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hpqN] using congrArg ZMod.val h
  have hfirst := segment_marked K X (0 : ZMod n) hp fun j hj hjp => by
    rw [zero_add]
    exact hclean (by omega) (by omega) (by omega) (by omega)
  have hsecond := segment_marked K X (p : ZMod n) hq fun j hj hjq => by
    rw [← Nat.cast_add]
    exact hclean (by omega) (by omega) (by omega) (by omega)
  have hthird := segment_marked K X ((p+q : ℕ) : ZMod n) hr fun j hj hjr => by
    rw [← Nat.cast_add]
    exact hclean (by omega) (by omega) (by omega) (by omega)
  calc
    _ = segment (fun t => X t*K) 0 (p+q+r) := by
      rw [word_eq_segment]
      exact congrArg (segment (fun t => X t*K) 0) hlen.symm
    _ = _ := by
      rw [segment_add _ _ (p+q) r, segment_add _ _ p q, zero_add, zero_add,
        hfirst, hsecond, hthird]
      simp only [mul_assoc]

end Monoid

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]

theorem trace_three (K : Matrix I I ℂ) (X : ZMod n → Matrix I I ℂ) {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hlen : p+q+r = n)
    (hX : ∀ t : ZMod n, t ≠ 0 → t ≠ (p : ZMod n) → t ≠ ((p+q : ℕ) : ZMod n) → X t = 1) :
    Matrix.trace (word fun t => X t*K) =
      Matrix.trace (X 0*K^p * X (p : ZMod n)*K^q * X ((p+q : ℕ) : ZMod n)*K^r) :=
  congrArg Matrix.trace (word_three K X hp hq hr hlen hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle
end
