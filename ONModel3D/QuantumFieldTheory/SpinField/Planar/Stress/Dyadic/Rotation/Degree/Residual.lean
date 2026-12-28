module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Slope

/-! # Support lines and normalized differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

variable {g : ℕ → ℝ → ℝ} {j x y : ℕ} {p N s : ℝ}

theorem residual_small (hs : 0 < s) (hp : 0 < p) (hx : x ≤ j) (hy : y ≤ 2*j)
    (h₁ : p * (↑(j+x) : ℝ) * height j s y ≤ g (j+x) (height j s y))
    (h₂ : g (j+x) (height j s y) ≤ (1+rise) * p * (↑(j+x) : ℝ) * height j s y) :
    |residual g j s p (x,y)| ≤ (j:ℝ)^2/1000000000 := by
  have hps := mul_pos hp hs
  let q : ℝ := ((j:ℝ)+x) * (2*(j:ℝ)+y)
  have he : (p * (↑(j+x) : ℝ) * height j s y)/(p*s) = q := by
    apply (div_eq_iff hps.ne').mpr
    unfold q height
    push_cast
    ring
  have hl := div_le_div_of_nonneg_right h₁ hps.le
  have hu := div_le_div_of_nonneg_right h₂ hps.le
  rw [he] at hl
  rw [mul_assoc (1+rise), mul_assoc (1+rise), mul_div_assoc (1+rise), he] at hu
  have hx' : (x:ℝ) ≤ j := by exact_mod_cast hx
  have hy' : (y:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast hy
  have hq : q ≤ 8*(j:ℝ)^2 := by
    have h := mul_le_mul (show (j:ℝ)+x ≤ 2*(j:ℝ) by linarith)
      (show 2*(j:ℝ)+y ≤ 4*(j:ℝ) by linarith) (by positivity) (by positivity)
    unfold q
    linarith only [h]
  change |g (j+x) (height j s y)/(p*s) - q| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  unfold rise at hu
  linarith only [hq,hu,sq_nonneg (j:ℝ)]

theorem residual_order (ho : InOrder g N) (hs : 0 < s) (hp : 0 < p)
    (hj : 2*(j:ℝ) ≤ N) (hy : height j s y ∈ Set.Icc (0:ℝ) (N^16)) :
    convexLine (fun x => residual g j s p (x,y)) j := by
  intro i hi
  have h₁ : (j:ℝ) + i + 2 ≤ N := by
    have h₂ : (i:ℝ)+2 ≤ j := by exact_mod_cast hi
    linarith
  have h := div_le_div_of_nonneg_right
    (ho (j+i) (by simpa only [Nat.cast_add] using h₁) _ hy) (mul_pos hp hs).le
  simp only [residual, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← Nat.add_assoc]
  rw [add_div, mul_div_assoc] at h
  linarith only [h]

theorem vertical_step (g : ℕ → ℝ → ℝ) (j x y : ℕ) (s p : ℝ) :
    residual g j s p (x,y+1) - residual g j s p (x,y) =
    (g (j+x) (height j s (y+1)) - g (j+x) (height j s y))/(p*s) - ((j:ℝ)+x) := by
  simp only [residual, Nat.cast_add, Nat.cast_one]
  ring

theorem bracket (hd : Supports g N) (hs : 0 < s) (hp : 0 < p) (hx : (↑(j+x):ℝ) ≤ N)
    (hy : ∀ i ≤ y+2, height j s i ∈ Set.Icc (0:ℝ) (N^16)) :
    ∃ m : ℤ,
      residual g j s p (x,y+1) - residual g j s p (x,y) ≤ 4*(m:ℝ)/p - ((j:ℝ)+x) ∧
      4*(m:ℝ)/p - ((j:ℝ)+x) ≤ residual g j s p (x,y+2) - residual g j s p (x,y+1) := by
  obtain ⟨m, hm⟩ := hd (j+x) hx _ (hy (y+1) (by omega))
  have h₁ := hm _ (hy y (by omega))
  have h₂ := hm _ (hy (y+2) le_rfl)
  have he : 4*(m:ℝ)/p = 4*(m:ℝ)*s/(p*s) := by field_simp
  refine ⟨m, ?_, ?_⟩
  · rw [vertical_step, he]
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_right (by rw [height_succ] at h₁ ⊢; linarith only [h₁])
      (mul_pos hp hs).le
  · rw [show y+2=y+1+1 by omega, vertical_step, he]
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ (mul_pos hp hs).le
    rw [show y+2=y+1+1 by omega, height_succ j (y+1)] at h₂
    rw [height_succ j (y+1)]
    linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
