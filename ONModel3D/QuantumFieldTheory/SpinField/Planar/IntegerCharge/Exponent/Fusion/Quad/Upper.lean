module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Standard

/-! Rescale the four opposite-sign distances to the unit annulus.
Each within-pair separation contributes one additional power of the
inverse radius, giving twice the full charge-two dimension. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Scaling Scaling.Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α r : ℝ}
  {x y u v : Point 2}

private theorem unit_range (hr : 0 < r) (hs : Range r x y) :
    Range 1 (r⁻¹ • x) (r⁻¹ • y) := by
  rw [Range, d_scale _ (inv_pos.mpr hr), le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr]
  constructor <;> linarith only [hs.1,hs.2]

theorem unit_span (hr : 0 < r) (hs : Span r x y u v) :
    Span 1 (r⁻¹ • x) (r⁻¹ • y) (r⁻¹ • u) (r⁻¹ • v) :=
  ⟨unit_range hr hs.1, unit_range hr hs.2.1, unit_range hr hs.2.2.1, unit_range hr hs.2.2.2⟩

theorem upper (h : Data ν S z μ Δ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ {x y u v : Point 2}, Span r x y u v →
      F ν z x y u v ≤ C * r^(-2*(2*Δ+α)) * d x y ^ α * d u v ^ α := by
  obtain ⟨C,hC,hb⟩ := standard h
  refine ⟨C,hC,?_⟩
  intro r hr x y u v hs
  have hu := unit_span hr hs
  have he := scale h (hu.cross zero_lt_one) r hr
  simp only [smul_inv_smul₀ hr.ne'] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_left (hb hu) (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [d_scale _ (inv_pos.mpr hr), d_scale _ (inv_pos.mpr hr),
    Real.mul_rpow (inv_pos.mpr hr).le (d_nonneg x y),
    Real.mul_rpow (inv_pos.mpr hr).le (d_nonneg u v),
    ← Real.rpow_neg_eq_inv_rpow,
    show -2*(2*Δ+α) = -4*Δ + -α + -α by ring, Real.rpow_add hr, Real.rpow_add hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
