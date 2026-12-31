module

public import ONModel3D.StatisticalMechanics.LeeYang.Admits
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! The partition function, normalized insertion and negative logarithmic
Hessian at a complex perturbation of a real action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response

open MeasureTheory LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+}

def Z (H : (I → Spin N) → ℝ) (f : (I → Spin N) → ℂ) : ℂ :=
  ∫ σ, Complex.exp ((H σ : ℂ) + f σ) ∂prior I N

def avg (H : (I → Spin N) → ℝ) (f X : (I → Spin N) → ℂ) : ℂ :=
  (∫ σ, X σ * Complex.exp ((H σ : ℂ) + f σ) ∂prior I N) / Z H f

def curve (H : (I → Spin N) → ℝ) (f X Y : (I → Spin N) → ℂ) : ℂ :=
  avg H f X * avg H f Y - avg H f (fun σ => Y σ * X σ)

theorem Z_zero (H : (I → Spin N) → ℝ) : Z H 0 = (partition H : ℂ) := by
  simp only [Z, Pi.zero_apply, add_zero, ← Complex.ofReal_exp, integral_complex_ofReal, partition]

theorem Z_zero_ne {H : (I → Spin N) → ℝ} (hH : Continuous H) : Z H 0 ≠ 0 := by
  rw [Z_zero]
  exact Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos hH).ne'

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response
end
