module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Prefix

/-! The finite signed identity is established on the real table
before any projection to an energy or charge sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book

open Finset Real

variable {k N : ℕ} {p q : ℝ}

def step (k N : ℕ) (p q : ℝ) (W : ℕ → ℕ → Set ℂ) (f : Set ℂ → ℝ) (j : ℕ) :=
  f (W N j ∩ Fan.region p q (Fan.angle k N (j+1))) -
    f (W N j ∩ Fan.region p q (Fan.angle k N j))

def corner (k : ℕ) (p q : ℝ) (W : ℕ → ℕ → Set ℂ) (f : Set ℂ → ℝ) (n j : ℕ) :=
  let E := Fan.region p q (Fan.angle k n j)
  let F := Fan.region p q (Fan.angle k n (j+1))
  let U := W n j
  let V := Fan.parent W n j
  f (U ∩ F) + f (V ∩ E) - f (U ∩ E) - f (V ∩ F)

theorem measure (hk : 0 < k) (N : ℕ) (hp : p ≤ q) (W : ℕ → ℕ → Set ℂ)
    (f : Set ℂ → ℝ) :
    f (Metric.ball 0 q) - f (Metric.ball 0 p) =
      total k N (step k N p q W f) (corner k p q W f) := by
  apply Complex.ofReal_injective
  have he := telescope hk N (Fan.region p q) (fun S => (f S : ℂ)) W
  rw [Fan.zero,Fan.full hp] at he
  simpa only [total,step,corner,Fan.increment,Fan.difference,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_sum] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book
end
