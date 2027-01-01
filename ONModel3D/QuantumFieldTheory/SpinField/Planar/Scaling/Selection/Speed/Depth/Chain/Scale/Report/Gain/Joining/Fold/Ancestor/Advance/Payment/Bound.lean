module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Collect the unique decaying factor in the reverse walk and count the degree paid by each propagated coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Payment

open Real
variable {k t M : ℕ} {B H δ : ℝ}

private theorem propagation (hB : 1 ≤ B) (ht : t ≤ M) :
    1 + 2*(4*B+1)*(4*B+1)*t ≤ 51*B^2*(1+M) := by
  have hb := zero_le_one.trans hB
  have hm : 1 ≤ (1:ℝ)+M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hs := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB (n := 2)) hm
  have h₁ : 4*B+1 ≤ 5*B := by linarith
  have h₂ : (t:ℝ) ≤ 1+M := (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ B^2*(1+M) + 2*(5*B)*(5*B)*(1+M) := by gcongr
    _ = _ := by ring

private theorem expenses (hB : 1 ≤ B) (ht : t ≤ M) :
    (t:ℝ)*B + 2*B^2 + B^4 ≤ 4*(1+M)*B^6 ∧
      (t:ℝ)*(4*B^4 + 4*B^6) ≤ 8*(1+M)*B^6 := by
  have hb := zero_le_one.trans hB
  have hm : 1 ≤ (1:ℝ)+M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₂ : (t:ℝ) ≤ 1+M := (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_left zero_le_one)
  have h₄ := pow_le_pow_right₀ hB (by decide : 4 ≤ 6)
  have hp := mul_le_mul h₂ (le_self_pow₀ hB (by decide : 6 ≠ 0)) hb (by positivity)
  have he := le_mul_of_one_le_left (pow_nonneg hb 6) hm
  constructor
  · linarith only [hp,he,h₄,pow_le_pow_right₀ hB (by decide : 2 ≤ 6)]
  calc
    _ ≤ (1+M:ℝ)*(4*B^6 + 4*B^6) := by gcongr
    _ = _ := by ring

theorem polynomial (hB : 1 ≤ B) (ht : t ≤ M) (hH : 0 ≤ H) (hd : 0 ≤ δ) :
    bill k t (2*crossPrice (B*δ) B (B*H) (B*H*δ)) (4*B+1) B (B*H*δ) B (B*H*δ) B ≤
      (12*51^k)*(1+M:ℝ)^(k+1)*B^(2*k+6)*δ*H := by
  let R := 1 + 2*(4*B+1)*(4*B+1)*t
  let V := 51*B^2*(1+M:ℝ)
  have hb := zero_le_one.trans hB
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hv : R ≤ V := propagation hB ht
  obtain ⟨ha,hc⟩ := expenses hB ht
  have h₀ := ha.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hr.trans hv) (n := k)))
  have h₁ := mul_le_mul hc (pow_le_pow_left₀ (zero_le_one.trans hr) hv k)
    (pow_nonneg (zero_le_one.trans hr) _) (by positivity)
  calc
    _ = ((t:ℝ)*B + 2*B^2 + B^4 + (t:ℝ)*(4*B^4+4*B^6)*R^k)*δ*H := by
      unfold bill crossPrice payment R
      ring
    _ ≤ (4*(1+M:ℝ)*B^6*V^k + 8*(1+M:ℝ)*B^6*V^k)*δ*H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add h₀ h₁) hd) hH
    _ = _ := by
      unfold V
      rw [mul_pow,mul_pow,← pow_mul,pow_add,pow_succ (1+M:ℝ)]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Payment
end
