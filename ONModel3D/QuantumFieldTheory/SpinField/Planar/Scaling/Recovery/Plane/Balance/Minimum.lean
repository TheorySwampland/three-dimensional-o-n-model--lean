module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize

/-! The same constrained positive weight works on the sixteen active factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open Optimize
open scoped MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix (G I) (G I) ℝ}

set_option synthInstance.maxSize 512 in
theorem constrained (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (ht : P.trace = 1) (hu : Q.trace = 1) {M d C c : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hC : C ≤ 4*M)
    (hl : Real.exp (-(C*d)) ≤ fidelity P Q)
    (ha : ∀ h ∈ box I (M*d), Four (tilt P h) c)
    (hb : ∀ h ∈ box I (M*d), Four (tilt Q h) c) :
    ∃ h ∈ box I (M*d), (3/4 : ℝ)^256 * Real.sqrt (price P h * price Q h⁻¹) ≤
      (4*c*c)^85 * fidelity P Q := by
  obtain ⟨h,hh,hm,_⟩ := Optimize.minimum hp hq ht hu (mul_pos hM hd).le
  have h₀ := positive hh
  have h₁ := ha h hh
  have h₂ := hb h⁻¹ (inverse hh)
  have hP := tilt_nonneg hp h₀
  have hQ := tilt_nonneg hq h₀.inv
  have he := (pow_le_pow_left₀ (Real.exp_pos _).le hl 2).trans
    (fidelity_le_price hp hq ht hu h₀)
  have hx := half_of_price hp hq ht hu hM hd hC hh hm he
    (first_nonneg hP).posSemidef.isHermitian (first_nonneg hQ).posSemidef.isHermitian
    h₁.shared h₂.shared
  have hf := h₁.lower h₂ hP hQ (tilt_trace hp ht h₀) (tilt_trace hq hu h₀.inv) hx
  refine ⟨h,hh,(mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)).trans_eq ?_⟩
  rw [mul_assoc,fidelity_tilt hp hq ht hu h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
