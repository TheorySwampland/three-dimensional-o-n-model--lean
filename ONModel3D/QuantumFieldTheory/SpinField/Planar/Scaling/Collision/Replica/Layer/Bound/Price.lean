module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Definition

/-! The vacuum of the remaining layers and the cost of one truncation
each contribute an exponential. Keep the square of the current layer's
cost separate when bounding both exponential factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

variable {L r U : ℝ}

theorem load_nonneg {a b : Site → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P N : Free.Legs) :
    0 ≤ Probe.load a b P N :=
  mul_nonneg (List.prod_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ha i.2) (List.prod_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hb i.2)

theorem price_mono (d : ℕ) (hL : 0 ≤ L) (hLU : L ≤ U) : price d L ≤ price d U := by
  unfold price
  gcongr

theorem charge_nonneg (d : ℕ) (hU : 0 ≤ U) : 0 ≤ charge d U :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (price_nonneg d (by positivity))) (by norm_num)

theorem exp_loss_le (d : ℕ) (hL : 0 ≤ L) (hLU : L ≤ U) (hrU : r ≤ U) :
    Real.exp (4 * L ^ 2) * Chain.loss d L r ≤ charge d U * r ^ 2 := by
  have hU := hL.trans hLU
  have he : 4 * L ^ 2 + 4 * r * L ≤ 8 * U ^ 2 := by
    calc
      _ ≤ 4 * U ^ 2 + 4 * U * U := by gcongr
      _ = _ := by ring
  have hp := price_mono d (L := 3 * L) (U := 3 * U) (by positivity) (by gcongr)
  rw [Chain.loss, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr he) hp
    (price_nonneg d (by positivity)) (Real.exp_pos _).le) (sq_nonneg _)).trans_eq ?_
  unfold charge
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
