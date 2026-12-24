module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Regular

/-! Observables with bounded first and second variations along a one-parameter
group. The second variation of a weighted observable is bounded by one square
and one exponential, uniformly up to time one, continuity/orbit-score.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

variable {Ω : Type*} [TopologicalSpace Ω] {T : Turn Ω} {E X Y W D D₁ D₂ : Ω → ℝ} {C K : ℝ}


/-- An observable with bounded first and second slopes. -/
structure IsSmooth (T : Turn Ω) (D D₁ D₂ : Ω → ℝ) (K : ℝ) : Prop where
  first : T.HasSlope D D₁
  second : T.HasSlope D₁ D₂
  bound_first : ∀ σ, |D₁ σ| ≤ K
  bound_second : ∀ σ, |D₂ σ| ≤ K

/-- The integrand which bounds all second derivatives. -/
def majorant (K : ℝ) (X D : Ω → ℝ) (σ : Ω) : ℝ := (|D σ| + K) ^ 2 + Real.exp (6 * |X σ|)

theorem second_weight_le (h : IsRegular T E X Y W C) (hD : IsSmooth T D D₁ D₂ K) {t : ℝ}
    (ht : |t| ≤ 1) (σ : Ω) :
    |(D₂ (T.move t σ) + (D₁ (T.move t σ) * X (T.move t σ) + D (T.move t σ) * Y (T.move t σ)) +
      (D₁ (T.move t σ) + D (T.move t σ) * X (T.move t σ)) * X (T.move t σ)) *
        Real.exp (E (T.move t σ) - E σ)| ≤
      (1 + C) * Real.exp (3 * C) * majorant K X D σ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.bound_second σ)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hD.bound_first σ)
  set x := |X σ| + C with hx
  have hx0 : 0 ≤ x := by positivity
  have hX : |X (T.move t σ)| ≤ x :=
    (h.abs_first t σ).trans (by rw [hx]; gcongr; exact mul_le_of_le_one_right hC ht)
  have hE : E (T.move t σ) - E σ ≤ x := by
    refine (le_abs_self _).trans ((h.abs_energy t σ).trans ?_)
    have h1 : |X σ| + C * |t| ≤ x := by rw [hx]; gcongr; exact mul_le_of_le_one_right hC ht
    calc _ ≤ x * 1 := mul_le_mul h1 ht (abs_nonneg _) hx0
      _ = x := mul_one x
  set d := |D σ| + K with hd
  have hd0 : 0 ≤ d := by positivity
  have hKd : K ≤ d := by rw [hd]; linarith [abs_nonneg (D σ)]
  have hDt : |D (T.move t σ)| ≤ d := by
    have h1 := hD.first.abs_sub_le (t := t) (σ := σ) fun s _ => hD.bound_first _
    have h2 := abs_sub_abs_le_abs_sub (D (T.move t σ)) (D σ)
    have h3 := mul_le_of_le_one_right hK ht
    rw [hd]
    linarith
  have b1 := hD.bound_first (T.move t σ)
  have b2 := hD.bound_second (T.move t σ)
  have b3 := h.bound_second (T.move t σ)
  generalize D₂ (T.move t σ) = d₂ at b2 ⊢
  generalize D₁ (T.move t σ) = d₁ at b1 ⊢
  generalize D (T.move t σ) = d₀ at hDt ⊢
  generalize X (T.move t σ) = x₀ at hX ⊢
  generalize Y (T.move t σ) = y₀ at b3 ⊢
  have p1 : |d₁ * x₀| ≤ d * x := by
    rw [abs_mul]; exact mul_le_mul (b1.trans hKd) hX (abs_nonneg _) hd0
  have p2 : |d₀ * y₀| ≤ d * C := by
    rw [abs_mul]; exact mul_le_mul hDt b3 (abs_nonneg _) hd0
  have p3 : |d₀ * x₀ * x₀| ≤ d * x * x := by
    rw [abs_mul, abs_mul]; gcongr
  have hpoly : |d₂ + (d₁ * x₀ + d₀ * y₀) + (d₁ + d₀ * x₀) * x₀| ≤ d * ((1 + C) * (1 + x) ^ 2) := by
    have h1 : d₂ + (d₁ * x₀ + d₀ * y₀) + (d₁ + d₀ * x₀) * x₀ =
        d₂ + d₁ * x₀ + d₀ * y₀ + d₁ * x₀ + d₀ * x₀ * x₀ := by ring
    have h2 : |d₂ + d₁ * x₀ + d₀ * y₀ + d₁ * x₀ + d₀ * x₀ * x₀| ≤
        d + d * x + d * C + d * x + d * x * x := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (b2.trans hKd) p1)) p2)) p1)) p3)
    rw [h1]
    refine h2.trans ?_
    have h3 : 0 ≤ d * (C * (2 * x + x ^ 2)) := by positivity
    nlinarith
  have hexp : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]
    gcongr
  rw [abs_mul, Real.abs_exp]
  calc _ ≤ d * ((1 + C) * Real.exp (2 * x)) * Real.exp x := by
        refine mul_le_mul (hpoly.trans ?_) (Real.exp_le_exp.mpr hE) (Real.exp_nonneg _) (by positivity)
        gcongr
    _ = (1 + C) * Real.exp (3 * C) * (d * Real.exp (3 * |X σ|)) := by
        have h1 : Real.exp (2 * x) * Real.exp x = Real.exp (3 * C) * Real.exp (3 * |X σ|) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hx]
          ring
        linear_combination (d * (1 + C)) * h1
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : Real.exp (6 * |X σ|) = Real.exp (3 * |X σ|) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
        rw [majorant, h1]
        nlinarith [sq_nonneg (d - Real.exp (3 * |X σ|)), sq_nonneg d,
          sq_nonneg (Real.exp (3 * |X σ|))]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
