module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An even number of lattice layers covers a physical interval with
less than two mesh steps of extra height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Height

open Critical Filter
open scoped Topology

/-- Round the physical thickness up to a whole even number of layers. -/
def evenHeight (a : Spacing) (d : ℝ) : ℕ := 2 * ⌈d/(2*a.val)⌉₊

theorem evenHeight_even (a : Spacing) (d : ℝ) : Even (evenHeight a d) :=
  ⟨⌈d/(2*a.val)⌉₊,two_mul _⟩

theorem evenHeight_pos (a : Spacing) {d : ℝ} (hd : 0 < d) : 0 < evenHeight a d :=
  Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (div_pos hd (mul_pos zero_lt_two a.property)))

theorem evenHeight_bounds (a : Spacing) {d : ℝ} (hd : 0 ≤ d) :
    d ≤ (evenHeight a d:ℝ)*a.val ∧ (evenHeight a d:ℝ)*a.val < d+2*a.val := by
  have hp : 0 < 2*a.val := mul_pos zero_lt_two a.property
  have hlo := (div_le_iff₀ hp).mp (Nat.le_ceil (d/(2*a.val)))
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hd hp.le)) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hhi
  have he : (evenHeight a d:ℝ)*a.val = (⌈d/(2*a.val)⌉₊ : ℝ)*(2*a.val) := by
    rw [evenHeight,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he]
  exact ⟨hlo,hhi⟩

theorem evenHeight_tendsto {a : ℕ → Spacing} (ha : Vanishing a) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (h0 : ∀ n, 0 ≤ d n) :
    Tendsto (fun n => (evenHeight (a n) (d n):ℝ)*(a n).val) atTop (𝓝 0) := by
  have ha' : Tendsto (fun n => (a n).val) atTop (𝓝 0) := ha
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (a n).property.le)
    (fun n => (evenHeight_bounds (a n) (h0 n)).2.le) ?_
  simpa only [mul_zero,add_zero] using hd.add (ha'.const_mul (2:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Height
end
