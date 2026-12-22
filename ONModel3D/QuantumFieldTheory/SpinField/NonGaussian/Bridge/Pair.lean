module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Continuity

/-! A double negative charge at the site of a time mark. All four
external radii are included, even when some positions coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

/-- Unnormalized insertion with two positive ends and two holes at `x`. -/
def pairSource (q : I → ℝ) (a b x : I) : ℝ :=
  Real.sqrt (q a) * Real.sqrt (q b) * q x *
    coefficient g.charge (g.weaken q) (evaluation a * evaluation b / evaluation x ^ 2)

/-- The three-site kernel `U_x(a,b)` of `non-gaussianity/clock/active.md`. -/
def pairResponse (q : I → ℝ) (a b x : I) : ℝ := pairSource g q a b x / vacuum g q

theorem continuous_pairSource (a b x : I) : Continuous fun q => pairSource g q a b x :=
  (((continuous_apply a).sqrt.mul (continuous_apply b).sqrt).mul (continuous_apply x)).mul
    (continuous_coefficient g _)

theorem continuous_pairResponse (a b x : I) : Continuous fun q => pairResponse g q a b x :=
  (continuous_pairSource g a b x).div (continuous_vacuum g) fun q => (vacuum_pos g q).ne'

theorem pairSource_nonneg {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    0 ≤ pairSource g q a b x :=
  mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hq x))
    (coefficient_nonneg _ (g.weaken_nonneg q) _)

theorem pairResponse_nonneg {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    0 ≤ pairResponse g q a b x :=
  div_nonneg (pairSource_nonneg g hq a b x) (vacuum_pos g q).le

theorem pairResponse_eq (q : I → ℝ) (a b x : I) :
    pairResponse g q a b x = Real.sqrt (q a) * Real.sqrt (q b) * q x *
      fourier g.charge (g.weaken q) (evaluation a * evaluation b / evaluation x ^ 2) := by
  rw [pairResponse,pairSource,vacuum,fourier,mul_div_assoc]

theorem pairSource_comm (q : I → ℝ) (a b x : I) :
    pairSource g q a b x = pairSource g q b a x := by
  rw [pairSource,pairSource,mul_comm (Real.sqrt (q a)),mul_comm (evaluation a)]

theorem pairResponse_comm (q : I → ℝ) (a b x : I) :
    pairResponse g q a b x = pairResponse g q b a x := by
  rw [pairResponse,pairResponse,pairSource_comm]

theorem pairResponse_mono {q r : I → ℝ} (hq : 0 ≤ q) (h : q ≤ r) (a b x : I) :
    pairResponse g q a b x ≤ pairResponse g r a b x := by
  rw [pairResponse_eq,pairResponse_eq]
  have h₁ := mul_le_mul (Real.sqrt_le_sqrt (h a)) (Real.sqrt_le_sqrt (h b))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine mul_le_mul (mul_le_mul h₁ (h x) (hq x)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) ?_
    (fourier_nonneg _ (g.weaken_nonneg q) _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ((hq x).trans (h x)))
  rw [fourier_eq,fourier_eq]
  exact comparison _ (g.weaken_nonneg q) (g.weaken_mono h) _ _ _

theorem pairSource_mono {q r : I → ℝ} (hq : 0 ≤ q) (h : q ≤ r) (a b x : I) :
    pairSource g q a b x ≤ pairSource g r a b x := by
  have hm := mul_le_mul (vacuum_mono g h) (pairResponse_mono g hq h a b x)
    (pairResponse_nonneg g hq a b x) (vacuum_pos g r).le
  rwa [pairResponse,pairResponse,mul_div_cancel₀ _ (vacuum_pos g q).ne',
    mul_div_cancel₀ _ (vacuum_pos g r).ne'] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
