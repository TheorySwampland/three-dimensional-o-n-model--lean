module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Cube
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Variance
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Result

/-! The window bound from the two variance estimates for visible polynomials.
The response to a small field comes from uniform-phase-diagram/ordering/bubble.md,
(1). No other input remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open Filter PhaseDiagram

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem exists_fieldResponse (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0)
    (hP : ∀ e b c : Fin N, e ≠ b → c ≠ b → c ≠ e → Response.Projected β e b c) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ e : Fin N, FieldResponse β e C₀ := by
  obtain ⟨C₁, h1, hb1⟩ := Response.exists_level_bound hN hβ hz hP
  obtain ⟨C₂, h2, hb2⟩ := Response.exists_factor_bound hN hβ hz hP
  refine ⟨max C₁ C₂, h1.le.trans (le_max_left _ _), fun e c h hh hh1 => ?_⟩
  filter_upwards [hb1 c e h hh hh1, hb2 c e h hh hh1] with n hn1 hn2
  exact ⟨hn1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hn2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (Nat.cast_nonneg _))⟩

/-- The input of the angle integration, given the variance bounds. -/
theorem windowBound_of_variance (hN : 12 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j)
    (hP : ∀ e b c : Fin N, e ≠ b → c ≠ b → c ≠ e → Response.Projected β e b c)
    (hQ : ∀ (c : Covering) (n : ℕ) (e a : Fin N), a ≠ e →
      PolynomialVariance β (c.map n) e a) : Angle.WindowBound N β i j := by
  classical
  obtain ⟨e, -, hei, hej⟩ := exists_axis (by omega : 4 ≤ N.val) i j i
  obtain ⟨a, hae, hai, haj⟩ := exists_axis (by omega : 4 ≤ N.val) i j e
  obtain ⟨C₀, hC₀, hR⟩ := exists_fieldResponse (by omega : 3 ≤ N.val) hβ hz hP
  exact windowBound hN hβ hz hij hei hej
    (fun c n => waveVariance hij hei hej hai haj (hQ c n e a hae)) hC₀ (hR e)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
