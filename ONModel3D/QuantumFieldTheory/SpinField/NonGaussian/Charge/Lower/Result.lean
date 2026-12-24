module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Average

/-! Lower bound (7) of the charge criterion. The sole separated dipole
estimate used here involves one fixed negative leg and one averaged leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory Lower

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem combine {a b c d z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    a*d + b*w + c*z ≤ (1+a+b+c) * (d+z+w) := by
  have hd' : d ≤ d + z + w := by linarith only [hz,hw]
  have hz' : z ≤ d + z + w := by linarith only [hd,hw]
  have hw' : w ≤ d + z + w := by linarith only [hd,hz]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd' ha)
      (mul_le_mul_of_nonneg_left hw' hb)) (mul_le_mul_of_nonneg_left hz' hc)).trans
    (by linarith only [hd,hz,hw])

theorem covariance_lower (hν : IsFreeBoundaryState β ν) (M : ℕ)
    (hleg : ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 0 < R → ∀ x ∈ box R, ∀ y ∈ box R,
      (R : ℝ) ≤ M * dist x y →
        Dipole.fixedAverage ν R x y ≤ A * Real.sqrt (Dipole.magnetic ν R) *
          Real.sqrt (Dipole.harmonic ν R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ} {D E : Finset Site}, 0 < R → Separated ν M R D E →
      1 / 128 ≤ C * (gap ν R + Real.sqrt (overlap ν R / mass ν R) +
        |cov ν (square ν R) (fun σ => average ν R D σ * average ν R E σ)|) := by
  obtain ⟨A,hA,hl⟩ := hleg
  obtain ⟨B,hB,hv⟩ := variance_upper hν
  let a : ℝ := A * Real.sqrt B
  have ha : 0 < a := by unfold a; positivity
  refine ⟨1 + 2*(M:ℝ)^3*B^2 + 4*M*B + a*B*M^2, by positivity, ?_⟩
  intro R D E hR hs
  have h := summed hν hs ha fun x hx y hy =>
    leg_le hν hA hB (hv R hR)
      (hl R hR y (hs.right hy) x (hs.left hx) (separated_dist hs hx hy))
  have hn : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (card_box_pos R)
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr hs.left_pos
  have he : 0 < (E.card : ℝ) := Nat.cast_pos.mpr hs.right_pos
  have hD : ((box R).card : ℝ) ≤ M * (D.card : ℝ) := by exact_mod_cast hs.card_left
  have hE : ((box R).card : ℝ) ≤ M * (E.card : ℝ) := by exact_mod_cast hs.card_right
  have hlower := normalize hn hd he (Nat.cast_nonneg M) ha hB (Threshold.boxSum_pos hν R)
    (div_pos (mass_pos hν R) hn) (variance_pos hν R) (gap_nonneg hν R)
    (Real.sqrt_nonneg _) (abs_nonneg _) hD hE (hv R hR) h
  exact hlower.trans (combine (by positivity) (by positivity) (by positivity)
    (gap_nonneg hν R) (Real.sqrt_nonneg _) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
