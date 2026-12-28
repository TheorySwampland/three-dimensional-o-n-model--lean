module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Frame

/-! # Quantitative contraction of each low-energy multiplier -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Real
variable {C R E p : ℝ}

variable {z t x y : ℂ} {q : ℝ}

/-- The correction to the cone costs one exponential for the height
and one for the surviving time interval. -/
private theorem room {a b u v w d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : d * exp (2*b) ≤ 1/16) (hu : a/2 * exp (-b) ≤ u - |v|)
    (hv : |v| ≤ a * exp b) (hw : |w| ≤ a * exp (-b) / 16) :
    a * exp (-b) / 4 ≤ u - |v| * (1+d) - |w| * (1+d) := by
  have hd' : d ≤ 1/16 :=
    (le_mul_of_one_le_right hd (one_le_exp (by positivity : 0 ≤ 2*b))).trans hc
  have h₁ : |v| * d ≤ a * exp (-b) / 16 := by
    calc
      _ ≤ a * exp b * d := mul_le_mul_of_nonneg_right hv hd
      _ = (d * exp (2*b)) * (a * exp (-b)) := by
        rw [mul_mul_mul_comm d, ← exp_add, show 2*b + -b = b by ring]
        ring
      _ ≤ (1/16)*(a * exp (-b)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have h₂ : |w| * (1+d) ≤ a * exp (-b) / 16 * 2 :=
    mul_le_mul hw (by linarith) (by positivity) (by positivity)
  linarith only [hu,h₁,h₂, show 0 ≤ a * exp (-b) by positivity]

private theorem loss (u : ℝ) {d : ℝ} (hp : |p| ≤ (1+d)*E) :
    -(|u| * (1+d))*E ≤ u*p := by
  rw [neg_mul, mul_assoc]
  refine le_trans ?_ (neg_abs_le _)
  rw [abs_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hp (abs_nonneg _))

/-- A rotation by a complex angle may be applied after a complex shear.
The last spatial coordinate can also vary in a small complex disk. -/
theorem Low.norm_multiplier_le (hp : Low C R E p) (hq : Low C R E q)
    (hC : 0 ≤ C) (hR : 0 < R)
    (h : |(space z.re t x).im| ≤ (time z.re t x).re / 2)
    (hb : C * R ^ (-(1/2:ℝ)) * exp (2 * |z.im|) ≤ 1/16)
    (hy : |y.im| ≤ (time z.re t x).re * exp (-|z.im|) / 16) :
    ‖multiplier R z t x y E p q‖ ≤
      exp (-(R * ((time z.re t x).re * exp (-|z.im|)/4) * E)) := by
  have ha : 0 ≤ (time z.re t x).re := by linarith only [(abs_nonneg _).trans h]
  obtain ⟨hu,hv⟩ := frame z t x h
  have hd := room ha (abs_nonneg _) (by positivity) hb hu hv hy
  rw [norm_multiplier, Real.exp_le_exp, neg_le_neg_iff, mul_assoc R _ E]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  linarith only [mul_le_mul_of_nonneg_right hd hp.1,
    loss (space z t x).im hp.2.2, loss y.im hq.2.2]

theorem Low.norm_multiplier_real_y (hp : Low C R E p) (hC : 0 ≤ C) (hR : 0 < R)
    (h : |(space z.re t x).im| ≤ (time z.re t x).re / 2)
    (hb : C * R ^ (-(1/2:ℝ)) * exp (2 * |z.im|) ≤ 1/16) (y q : ℝ) :
    ‖multiplier R z t x y E p q‖ ≤
      exp (-(R * ((time z.re t x).re * exp (-|z.im|)/4) * E)) := by
  have ha : 0 ≤ (time z.re t x).re := by linarith only [(abs_nonneg _).trans h]
  have he : ‖multiplier R z t x y E p q‖ = ‖multiplier R z t x y E p p‖ := by
    simp only [norm_multiplier, Complex.ofReal_im, zero_mul]
  rw [he]
  exact hp.norm_multiplier_le hp hC hR h hb (by rw [Complex.ofReal_im, abs_zero]; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
