module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Reading
import Mathlib.Tactic.Linarith

/-! Pointwise data for second-order Taylor expansions of compact
real tests on the common observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical Set

variable {R A B s : ℝ} {f g x x₀ x₁ x₂ : RealTest}

def Local (R A : ℝ) (f : RealTest) : Prop :=
  (∀ y, 2*R < ‖y‖ → f y = 0) ∧ ∀ y, |f y| ≤ A

structure Expansion (R A s : ℝ) (x x₀ x₁ x₂ : RealTest) : Prop where
  base : Local R A x₀
  first : Local R A x₁
  second : Local R A x₂
  error : Local R (A*s^3) (x - x₀ - s • x₁ - s^2 • x₂)

theorem Local.zero (R : ℝ) (hA : 0 ≤ A) : Local R A 0 :=
  ⟨fun _ _ => rfl,fun _ => by simpa using hA⟩

theorem Local.mono (hf : Local R A f) (h : A ≤ B) : Local R B f :=
  ⟨hf.1,fun y => (hf.2 y).trans h⟩

theorem Local.add (hf : Local R A f) (hg : Local R B g) : Local R (A+B) (f+g) := by
  constructor
  · intro y hy
    rw [add_apply,hf.1 y hy,hg.1 y hy,zero_add]
  · intro y
    rw [add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hf.2 y) (hg.2 y))

theorem Local.smul (hf : Local R A f) (hs : 0 ≤ s) : Local R (s*A) (s • f) := by
  constructor
  · intro y hy
    rw [smul_apply,smul_eq_mul,hf.1 y hy,mul_zero]
  · intro y
    rw [smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hf.2 y) hs

theorem Expansion.mono (hx : Expansion R A s x x₀ x₁ x₂) (hs : 0 ≤ s)
    (h : A ≤ B) : Expansion R B s x x₀ x₁ x₂ :=
  ⟨hx.base.mono h,hx.first.mono h,hx.second.mono h,
    hx.error.mono (mul_le_mul_of_nonneg_right h (pow_nonneg hs _))⟩

theorem Expansion.linear (hx : Expansion R A s x x₀ x₁ x₂) (hs : s ∈ Icc (0:ℝ) 1) :
    Local R (2*A*s^2) (x - x₀ - s • x₁) := by
  have h := hx.error.add (hx.second.smul (sq_nonneg s))
  rw [sub_add_cancel] at h
  have hA := (abs_nonneg _).trans (hx.first.2 0)
  exact h.mono (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hA (sq_nonneg s))])

theorem Expansion.constant (hx : Expansion R A s x x₀ x₁ x₂) (hs : s ∈ Icc (0:ℝ) 1) :
    Local R (3*A*s) (x - x₀) := by
  have h := (hx.linear hs).add (hx.first.smul hs.1)
  rw [sub_add_cancel] at h
  have hA := (abs_nonneg _).trans (hx.first.2 0)
  exact h.mono (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hA hs.1)])

theorem Expansion.value (hx : Expansion R A s x x₀ x₁ x₂) (hs : s ∈ Icc (0:ℝ) 1) :
    Local R (4*A) x := by
  have h := (hx.constant hs).add hx.base
  rw [sub_add_cancel] at h
  have hA := (abs_nonneg _).trans (hx.first.2 0)
  exact h.mono (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 hA])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
