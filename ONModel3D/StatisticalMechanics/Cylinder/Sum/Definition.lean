module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Peak
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Transform
import Mathlib.Tactic

/-! A time-frequency row at a fixed transverse momentum. Only the
constant space-time coefficient is omitted. The layer difference
vanishes there before summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum

open Shape Excess Real

def spectral (N L : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (δ : ℝ) (i : Fin N)
    (k : Momentum) (j : ℤ) : ℝ :=
  if (j,k) = (0 : Frequency) then 0
  else restricted L M (scaledSpectrum N L β ρ m M (lower δ L) i) (j,k)

def phase (r M : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (((2*π*j*((r:ℝ)/2)/M : ℝ) : ℂ) * Complex.I)

variable {N L : ℕ+} {β ρ m δ : ℝ} {M : ℕ} [NeZero M] {i : Fin N} {k : Momentum} {j : ℤ}

theorem spectral_apply (hf : fundamental L M (j,k)) (hz : (j,k) ≠ (0 : Frequency)) :
    spectral N L β ρ m M δ i k j = scaledSpectrum N L β ρ m M (lower δ L) i (j,k) := by
  rw [spectral,ite_eq_right hz,restricted_apply hf]

theorem spectral_outside (hf : ¬fundamental L M (j,k)) :
    spectral N L β ρ m M δ i k j = 0 := by
  rw [spectral,restricted_zero hf,ite_self]

theorem spectral_zero : spectral N L β ρ m M δ i 0 0 = 0 :=
  ite_eq_left rfl

theorem phase_zero (r M : ℕ) : phase r M 0 = 1 := by simp [phase]

theorem phase_norm (r M : ℕ) (j : ℤ) : ‖phase r M j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum
end
