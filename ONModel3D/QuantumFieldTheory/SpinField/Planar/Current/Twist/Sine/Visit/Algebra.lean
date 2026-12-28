module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Cube

/-! Normalizing the moment comparison at the natural work and
duration scales. The resulting constants are independent of work,
including when the work tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

def bound (κ d : ℝ) := 2 * d^3 + 32 * (3*κ^2*2*d)^3

theorem bound_pos {κ d : ℝ} (hd : 0 < d) : 0 < bound κ d := by
  unfold bound
  positivity

theorem allowance_le {κ d W H : ℝ} (hd : 0 < d) (hw : 0 < W) (hh : 0 < H)
    (hs : W * H ≤ 1) :
    allowance κ (d * W) (1 + (H * W)⁻¹) * H ^ 3 ≤ bound κ d := by
  have he : (1 + (H * W)⁻¹) * W * H = W * H + 1 := by field_simp
  have h₁ : d * W * H ≤ d := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hd.le hs
  have h₂ : 3 * κ^2 * (1 + (H * W)⁻¹) * (d*W) * H ≤ 3 * κ^2 * 2 * d := by
    calc
      _ = 3 * κ^2 * ((1 + (H*W)⁻¹)*W*H) * d := by ring
      _ ≤ _ := by rw [he]; gcongr; linarith only [hs]
  unfold allowance bound
  rw [add_mul,mul_assoc 2,mul_assoc 32,← mul_pow,← mul_pow]
  gcongr

def trial (H W U : ℝ) := (H * (W*U)^2)⁻¹

theorem trial_pos {H W U : ℝ} (hh : 0 < H) (hw : 0 < W) (hu : 0 < U) :
    0 < trial H W U := by unfold trial; positivity

theorem normalized {H W U V A C D M : ℝ}
    (hh : 0 < H) (hw : 0 < W) (hu : 0 < U) (hv : 0 < V)
    (ha : A * H^3 ≤ C)
    (hm : 2 * trial H W U * (W^2 * M) ≤
      A * (V * (2*H)) + trial H W U ^ 2 * (V * (D * (W*U)^4))) :
    H * M / V ≤ (C + D/2) * U^2 := by
  have he := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ H^2 * U^2 / (2*V))
  have h₁ : H^2 * U^2 / (2*V) * (2 * trial H W U * (W^2 * M)) = H * M / V := by
    unfold trial
    field_simp
  have h₂ : H^2 * U^2 / (2*V) *
      (A * (V * (2*H)) + trial H W U ^ 2 * (V * (D * (W*U)^4))) =
        (A * H^3 + D/2) * U^2 := by
    unfold trial
    field_simp
  rw [h₁,h₂] at he
  exact he.trans (mul_le_mul_of_nonneg_right (add_le_add ha le_rfl) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
