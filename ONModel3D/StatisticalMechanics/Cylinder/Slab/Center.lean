module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Enumeration
import Mathlib.Tactic

/-! An integer lift of the unperturbed centers. Its extra delay is
nondecreasing through the gap between batches and the final wrap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

def delay (L : ℕ+) (a k d j : ℕ) : ℤ :=
  if j < 2*a then 0 else
  if j < 4*a then ↑(L.val / 2 + 2*k) - ↑(2*a*d)
  else ↑L.val - ↑(4*a*d)

def center (L : ℕ+) (rev : Bool) (a k d j : ℕ) : ℤ :=
  origin rev a d + (j:ℤ)*d + delay L a k d j

theorem delay_mono (L : ℕ+) (ha : 0 < a) (hd : 16*a*d ≤ L.val) (hk : 10*k ≤ d) :
    Monotone (delay L a k d) := by
  intro i j hij
  have had : d ≤ a*d := le_mul_of_one_le_left (Nat.zero_le d) ha
  rw [mul_assoc] at hd
  simp only [delay, mul_assoc]
  split_ifs <;> omega

theorem center_next (L : ℕ+) (rev : Bool) (ha : 0 < a) (hd : 16*a*d ≤ L.val)
    (hk : 10*k ≤ d) (j : ℕ) :
    center L rev a k d j + d ≤ center L rev a k d (j+1) := by
  have h := delay_mono L ha hd hk (show j ≤ j+1 from Nat.le_succ j)
  unfold center
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  omega

theorem center_wrap (L : ℕ+) (rev : Bool) (ha : 0 < a) (k d : ℕ) :
    center L rev a k d (4*a) = center L rev a k d 0 + L.val := by
  have h : ¬4*a < 2*a := by omega
  have h' : 0 < 2*a := by omega
  simp [center, delay, h, h']

theorem center_number (L : ℕ+) (rev : Bool) (k d : ℕ) (i : Label a) :
    center L rev a k d (number rev i).val =
      (if i.1 then ↑(L.val/2 + 2*k) else 0) +
      (if rev then -↑(i.2.val*d) else ↑(i.2.val*d)) := by
  rw [← orient_shift]
  have hv : (number rev i).val = (if i.1 then 2*a else 0) + (orient rev i.2).val := rfl
  have hi := (number rev i).isLt
  have he := (orient rev i.2).isLt
  unfold center delay
  rw [ite_eq_left hi]
  cases h : i.1
  · simp only [h, Bool.false_eq_true, ite_false, zero_add] at hv ⊢
    rw [hv, ite_eq_left he, add_zero]
  simp only [h, ite_true] at hv ⊢
  rw [ite_eq_right (show ¬(number rev i).val < 2*a by omega), hv]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
