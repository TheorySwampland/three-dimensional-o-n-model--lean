module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Block
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.Linarith

/-! Fix the accuracy before the block length. Only after fixing that
length do we choose its starting threshold. The resulting additive
constant can depend on the accuracy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

open Filter

theorem Fixed.approx {u : ℕ → ℝ} {p : ℝ} (h : Fixed u p) : Approx u p := by
  obtain ⟨C,hC,hc⟩ := h
  have hu : ∀ᶠ i : ℕ in atTop, |u (i+1) - u i| ≤ C + |p| := by
    filter_upwards [hc 1] with i hi
    rw [Nat.cast_one,mul_one] at hi
    simpa only [sub_zero] using
      (abs_sub_le (u (i+1) - u i) p 0).trans (add_le_add hi le_rfl)
  obtain ⟨B,hB⟩ := (isBoundedUnder_of_eventually_le hu).bddAbove_range
  have hb (i : ℕ) : |u (i+1) - u i| ≤ B := hB ⟨i,rfl⟩
  intro ε hε
  obtain ⟨m,hm'⟩ := exists_nat_gt (C/ε)
  have hm : 0 < m := Nat.cast_pos.mp ((div_nonneg hC hε.le).trans_lt hm')
  have hcost := (div_lt_iff₀' hε).mp hm'
  have hupper : ∀ᶠ i : ℕ in atTop, u (i+m) - u i ≤ (p+ε)*m :=
    (hc m).mono fun _ hi => by linarith only [hcost,(abs_le.mp hi).2]
  have hlower : ∀ᶠ i : ℕ in atTop, -u (i+m) - -u i ≤ (-p+ε)*m :=
    (hc m).mono fun _ hi => by linarith only [hcost,(abs_le.mp hi).1]
  have hb' (i : ℕ) : |-u (i+1) - -u i| ≤ B := by
    rw [neg_sub_neg,abs_sub_comm]
    exact hb i
  obtain ⟨D,hD,hd⟩ := of_block hm hupper ⟨B,hb⟩
  obtain ⟨E,_,he⟩ := of_block (u := fun i => -u i) hm hlower ⟨B,hb'⟩
  refine ⟨max D E,hD.trans (le_max_left ..),fun i j hij => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [he i j hij,le_max_right D E]
  · linarith only [hd i j hij,le_max_left D E]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log
