module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Propagate bounds through a binary subdivision. The price of
a level counts every interval at that level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Set Real

abbrev Field := ℝ × ℝ → ℝ

def price (e : ℕ → ℝ) (k : ℕ) (b : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, 2^j*e j)+2^k*b

theorem tree {u : ℕ → ℕ → Field} {v : ℕ → Field} {e a : ℕ → ℝ}
    {k : ℕ} {b : ℝ}
    (hu : ∀ j < k, ∀ i < 2^j,
      Bounds (e j) fun z => u j i z - u (j+1) (2*i) z - u (j+1) (2*i+1) z)
    (hv : ∀ j < k, Bounds (a j) fun z => v j z - 2*v (j+1) z)
    (hk : ∀ i < 2^k, Bounds b fun z => u k i z - v k z) :
    Bounds (price (fun j => e j+a j) k b) fun z => u 0 0 z-v 0 z := by
  induction k generalizing b with
  | zero =>
    simpa only [price,Finset.range_zero,Finset.sum_empty,pow_zero,one_mul,zero_add] using
      hk 0 (by norm_num)
  | succ k ih =>
    have h₁ (i : ℕ) (hi : i < 2^k) :
        Bounds (e k+a k+(b+b)) fun z => u k i z-v k z := by
      have hh : 2*i+1 < 2^(k+1) := by rw [pow_succ]; omega
      refine (((hu k (Nat.lt_succ_self _) i hi).sub (hv k (Nat.lt_succ_self _))).add
        ((hk (2*i) (by omega)).add (hk _ hh))).congr fun z _ => ?_
      ring
    have he := ih (fun j hj => hu j (Nat.lt_succ_of_lt hj))
      (fun j hj => hv j (Nat.lt_succ_of_lt hj)) h₁
    exact he.weaken (le_of_eq (by unfold price; rw [Finset.sum_range_succ,pow_succ]; ring))

def mark (j i : ℕ) := 2*π*(i:ℝ)/(2:ℝ)^j

theorem even (i j : ℕ) : mark (j+1) (2*i) = mark j i := by
  simp only [mark,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem next (i j : ℕ) : mark (j+1) (2*i+2) = mark j (i+1) := by
  rw [show 2*i+2 = 2*(i+1) by omega,even]

theorem width (i j : ℕ) : mark j (i+1)-mark j i = 2*π/(2:ℝ)^j := by
  simp only [mark,Nat.cast_add,Nat.cast_one]
  ring

theorem half (i j : ℕ) : mark j (i+1)-mark (j+1) (2*i+1) ∈ Ioc 0 π := by
  rw [← next,width,pow_succ]
  have hh : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  constructor
  · positivity
  field_simp
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
