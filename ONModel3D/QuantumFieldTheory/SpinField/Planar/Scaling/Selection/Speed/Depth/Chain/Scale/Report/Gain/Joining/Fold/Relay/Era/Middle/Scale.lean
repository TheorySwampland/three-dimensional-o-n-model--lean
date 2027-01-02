module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Kernel

/-! Undo the signed offset of the terminal radius after expanding the measured observable. The lower column retains its own volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open WordJet PowerSeries Lag

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {S : System Ω κ}
    {B R ρ A α r E : ℝ} {O X : Ω → Direction} {n k m q : ℕ} {F : Direction}

theorem scaled (hr : R*B^n = α*r) (hα : 0 < α)
    (hm : m ≤ n) (hρ : 0 ≤ ρ) (hd : ρ < 1) (hA : 1 ≤ A)
    (hq : q ≤ k) (h : Estimate S B R O X n q ρ A)
    (he : testNorm k 1 (F - S.law.law (O*X)) ≤ E) :
    |coeff q (C (r^3) * F) - (α^3)⁻¹ * recent (arm S B O n) (value S B R X n) m q| ≤
      |r^3| * E + |(α^3)⁻¹| * (Era.charge κ q ρ * A^2 * ρ^m) := by
  have hv : (α^3)⁻¹ * volume B R n = r^3 := by
    rw [volume,hr,mul_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hα.ne'),one_mul]
  have hl := (Density.Residue.observe (v := F-S.law.law (O*X)) hq).trans he
  have hu := tail S B R O X n q hm hρ hd hA h
  refine (abs_sub_le _ ((α^3)⁻¹*coeff q (observed S B R O X n)) _).trans
    (add_le_add ?_ ?_)
  · rw [observed,coeff_C_mul,coeff_C_mul,← mul_assoc,hv,← mul_sub,abs_mul]
    rw [map_sub] at hl
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
