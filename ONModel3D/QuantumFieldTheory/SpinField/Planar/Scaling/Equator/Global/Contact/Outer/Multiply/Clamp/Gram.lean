module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Amplitude

/-! Weighted indicator columns have a diagonal Gram matrix.
Regularization therefore acts by a scalar on each label column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Matrix

variable {X I : Type} [DecidableEq I]

def weights (m : X → ℝ) (a : X → I) : Matrix X I ℝ :=
  Matrix.of fun x i => if a x = i then m x else 0

def wave (m : X → ℝ) (a : X → I) : Matrix X I ℝ :=
  (weights m a).map Real.sqrt

theorem wave_apply (m : X → ℝ) (a : X → I) (x : X) (i : I) :
    wave m a x i = if a x = i then Real.sqrt (m x) else 0 := by
  by_cases h : a x = i <;> simp [wave,weights,h]

omit [DecidableEq I] in
def reference (m : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => Real.sqrt (m x) * Real.sqrt (m y)

variable [Fintype X]

def mass (m : X → ℝ) (a : X → I) (i : I) : ℝ :=
  ∑ x, if a x = i then m x else 0

theorem mass_nonneg {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (a : X → I) (i : I) :
    0 ≤ mass m a i := Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hm]

theorem gram {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (a : X → I) :
    (wave m a)ᵀ * wave m a = diagonal (mass m a) := by
  exact Channel.conditional_gram (weights m a) a
    (fun x i => by simp only [weights,Matrix.of_apply]; split_ifs <;> simp [hm])
    (fun x i hi => by simp [weights,hi])

variable [Fintype I]

def clamp (m : X → ℝ) (a : X → I) (r : ℝ) : Matrix X X ℝ :=
  wave m a * diagonal (fun i => (mass m a i + r)⁻¹) * (wave m a)ᵀ

theorem clamp_wave {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (a : X → I) (r : ℝ) :
    clamp m a r * wave m a =
      wave m a * diagonal (fun i => mass m a i / (mass m a i + r)) := by
  have h (i : I) : (mass m a i + r)⁻¹ * mass m a i = mass m a i / (mass m a i + r) := by
    rw [div_eq_mul_inv,mul_comm]
  simp only [clamp,Matrix.mul_assoc,gram hm,diagonal_mul_diagonal,h]

theorem clamp_transpose (m : X → ℝ) (a : X → I) (r : ℝ) :
    (clamp m a r)ᵀ = clamp m a r := by
  simp only [clamp,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
