module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Heat

/-! # Reserving two equal blocks of genuine heat steps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Real
variable {C R E p : ℝ}

variable {z t x y : ℂ} {q γ η : ℝ}

def reserve (R γ η b : ℝ) : ℕ := ⌊R * γ * η * exp (-|b|) / 32⌋₊

def remainder (s : ℕ) (R : ℝ) (z t x y : ℂ) (E p q : ℝ) : ℂ :=
  (exp (2 * s * E) : ℂ) * multiplier R z t x y E p q

theorem reassemble (s : ℕ) (R : ℝ) (z t x y : ℂ) (E p q : ℝ) :
    (exp (-(s * E)) : ℂ) * remainder s R z t x y E p q * (exp (-(s * E)) : ℂ) =
      multiplier R z t x y E p q := by
  unfold remainder
  have he : exp (-(s*E)) * exp (2*s*E) * exp (-(s*E)) = 1 := by
    rw [← exp_add, ← exp_add, show -(s*E)+2*s*E + -(s*E) = 0 by ring, exp_zero]
  calc
    _ = ((exp (-(s*E)) * exp (2*s*E) * exp (-(s*E)) : ℝ) : ℂ) *
        multiplier R z t x y E p q := by push_cast; ring
    _ = _ := by rw [he, Complex.ofReal_one, one_mul]

theorem reserve_le (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hη : 0 ≤ η) (b : ℝ)
    {a : ℝ} (ha : γ*η/4 ≤ a) :
    2 * (reserve R γ η b : ℝ) ≤ R * (a * exp (-|b|)/4) := by
  have hh : (reserve R γ η b : ℝ) ≤ R * γ * η * exp (-|b|) / 32 :=
    Nat.floor_le (by positivity)
  linarith only [hh, mul_le_mul_of_nonneg_left ha (show 0 ≤ R * exp (-|b|) by positivity)]

theorem reserve_ge {b : ℝ} (h : 64 ≤ R * γ * η * exp (-|b|)) :
    R * γ * η * exp (-|b|) / 64 ≤ (reserve R γ η b : ℝ) := by
  unfold reserve
  linarith only [h, Nat.lt_floor_add_one (R * γ * η * exp (-|b|)/32)]

theorem reserve_pos {b : ℝ} (h : 64 ≤ R * γ * η * exp (-|b|)) :
    1 ≤ reserve R γ η b := by
  have ht : 1 ≤ (reserve R γ η b : ℝ) := by linarith only [reserve_ge h, h]
  exact_mod_cast ht

/-- Every interval remaining after the two heat factors is contractive. -/
theorem Low.norm_remainder_le (hp : Low C R E p) (hq : Low C R E q)
    (hC : 0 ≤ C) (hR : 0 < R)
    (h : |(space z.re t x).im| ≤ (time z.re t x).re / 2)
    (hb : C * R ^ (-(1/2:ℝ)) * exp (2 * |z.im|) ≤ 1/16)
    (hy : |y.im| ≤ (time z.re t x).re * exp (-|z.im|) / 16)
    {s : ℕ} (hs : 2 * (s:ℝ) ≤ R * ((time z.re t x).re * exp (-|z.im|)/4)) :
    ‖remainder s R z t x y E p q‖ ≤ 1 := by
  rw [remainder, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hp.norm_multiplier_le hq hC hR h hb hy)
    (exp_pos _).le).trans ?_
  rw [← exp_add, Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right hs hp.1]

theorem Low.reserve_bound (hp : Low C R E p) (hq : Low C R E q)
    (hC : 0 ≤ C) (hR : 0 < R)
    (h : |(space z.re t x).im| ≤ (time z.re t x).re / 2)
    (hb : C * R ^ (-(1/2:ℝ)) * exp (2 * |z.im|) ≤ 1/16)
    (hy : |y.im| ≤ (time z.re t x).re * exp (-|z.im|) / 16)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (ha : γ*η/4 ≤ (time z.re t x).re) :
    ‖remainder (reserve R γ η z.im) R z t x y E p q‖ ≤ 1 :=
  hp.norm_remainder_le hq hC hR h hb hy (reserve_le hR.le hγ hη _ ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
