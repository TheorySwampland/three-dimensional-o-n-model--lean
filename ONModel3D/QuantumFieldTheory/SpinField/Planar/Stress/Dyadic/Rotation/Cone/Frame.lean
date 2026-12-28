module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Definition

/-! # The two real combinations of a complex plane rotation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Real
variable {C R E p : ℝ}

variable {z t x y : ℂ}

/-- The Euclidean time coordinate and the imaginary part of the transverse
coordinate diagonalize the change in angular height. -/
theorem time_space (z t x : ℂ) :
    (time z t x).re + (space z t x).im =
      ((time z.re t x).re + (space z.re t x).im) * exp (-z.im) ∧
    (time z t x).re - (space z t x).im =
      ((time z.re t x).re - (space z.re t x).im) * exp z.im := by
  unfold time space
  rw [Complex.sin_eq z, Complex.cos_eq z]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re,
    Complex.cosh_ofReal_im, Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

/-- A readily checked cone condition before applying the imaginary angle. -/
theorem frame (z t x : ℂ)
    (h : |(space z.re t x).im| ≤ (time z.re t x).re / 2) :
    (time z.re t x).re / 2 * exp (-|z.im|) ≤ (time z t x).re - |(space z t x).im| ∧
      |(space z t x).im| ≤ (time z.re t x).re * exp |z.im| := by
  let a := (time z.re t x).re
  let d := (space z.re t x).im
  change |d| ≤ a/2 at h
  have ha : 0 ≤ a := by linarith only [(abs_nonneg _).trans h]
  have hd := abs_le.mp h
  have h₁ : a / 2 ≤ a+d := by linarith only [hd]
  have h₂ : a / 2 ≤ a-d := by linarith only [hd]
  have h₃ : a+d ≤ 2*a := by linarith only [hd]
  have h₄ : a-d ≤ 2*a := by linarith only [hd]
  have hp : a/2 * exp (-|z.im|) ≤ (a+d) * exp (-z.im) :=
    mul_le_mul h₁ (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))
      (exp_pos _).le ((div_nonneg ha zero_le_two).trans h₁)
  have hm : a/2 * exp (-|z.im|) ≤ (a-d) * exp z.im :=
    mul_le_mul h₂ (Real.exp_le_exp.mpr (neg_abs_le _))
      (exp_pos _).le ((div_nonneg ha zero_le_two).trans h₂)
  have hu : (a+d) * exp (-z.im) ≤ 2*a * exp |z.im| :=
    mul_le_mul h₃ (Real.exp_le_exp.mpr (neg_le_abs _)) (exp_pos _).le (by positivity)
  have hv : (a-d) * exp z.im ≤ 2*a * exp |z.im| :=
    mul_le_mul h₄ (Real.exp_le_exp.mpr (le_abs_self _)) (exp_pos _).le (by positivity)
  obtain ⟨he,hf⟩ := time_space z t x
  change _ = (a+d) * exp (-z.im) at he
  change _ = (a-d) * exp z.im at hf
  rw [← he] at hu hp
  rw [← hf] at hv hm
  have ht : 0 ≤ a/2 * exp (-|z.im|) := by positivity
  change a/2 * _ ≤ _ ∧ _ ≤ a * _
  rw [le_sub_comm, abs_le, abs_le]
  constructor <;> constructor <;> linarith only [hu,hv,hp,hm,ht]

theorem norm_multiplier (R : ℝ) (z t x y : ℂ) (E p q : ℝ) :
    ‖multiplier R z t x y E p q‖ =
      exp (-(R * ((time z t x).re * E + (space z t x).im * p + y.im * q))) := by
  rw [multiplier, Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
