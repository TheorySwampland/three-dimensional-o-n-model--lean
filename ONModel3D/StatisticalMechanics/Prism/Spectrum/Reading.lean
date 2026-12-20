module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Position
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Constant

/-! Half-integer samples are expectations of adjacent-layer tests.
Their limits agree by strip sampling, as in ising-ii/prism/sampling.md,
lines 18–32 and 95–100. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory Sampling
open scoped Topology

variable {N : ℕ+} {S : Finset Site}

def reading (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (D : C(Pattern N S × Pattern N S, ℝ)) (t : ℤ) : ℂ :=
  ↑(∫ σ, readTest k D t σ ∂μ.toMeasure)

theorem norm_reading_le (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (D : C(Pattern N S × Pattern N S, ℝ)) (t : ℤ) : ‖reading μ k D t‖ ≤ ‖D‖ := by
  rw [reading, Complex.norm_real]
  refine (norm_integral_le_of_norm_le_const
    (ae_of_all _ (readTest k D t).norm_coe_le_norm)).trans ?_
  rw [probReal_univ, mul_one]
  exact norm_readTest_le k D t

theorem continuous_reading (k : Fin 3) (D : C(Pattern N S × Pattern N S, ℝ)) (t : ℤ) :
    Continuous (fun μ => reading μ k D t) :=
  Complex.continuous_ofReal.comp (ProbabilityMeasure.continuous_integral_continuousMap
    (readTest k D t))

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C : ℝ} {f : ℕ → ℂ → ℂ}
  {μ : ℕ → ProbabilityMeasure (SpinConfiguration N)} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem samples_of_readings (k : Fin 3) (D : C(Pattern N S × Pattern N S, ℝ))
    (p : ℕ → ℤ) (hw : Tendsto r atTop atTop)
    (hrate : Tendsto (fun n => B n - 2 * Real.log (r n : ℝ)) atTop atBot)
    (hC : ‖D‖ ≤ C) (hμ : Tendsto μ atTop (𝓝 ν))
    (hs : ∀ᶠ n in atTop, (0 ≤ B n ∧
      (∀ z : ℂ, |z.re| ≤ (r n : ℝ) → DifferentiableAt ℂ (f n) z) ∧
      (∀ z : ℂ, |z.re| ≤ (r n : ℝ) → ‖f n z‖ ≤ C * Real.exp (B n * |z.re|))) ∧
      ∀ j < r n / 2, f n (halfIndex j) = reading (μ n) k D (p j)) :
    Samples r B C f (fun j => reading ν k D (p j)) := by
  refine ⟨hw, hrate, (norm_nonneg D).trans hC, hs.mono (fun _ h => h.1), ?_, ?_⟩
  · filter_upwards [hs] with n hn j hj
    rw [hn.2 j hj]
    exact (norm_reading_le _ _ _ _).trans hC
  · intro j
    refine (((continuous_reading k D (p j)).tendsto ν).comp hμ).congr' ?_
    filter_upwards [hs, hw.eventually (eventually_ge_atTop (2 * (j + 1)))] with n hn hn'
    exact (hn.2 j (by omega)).symm

theorem eq_of_strip (k : Fin 3) (D : C(Pattern N S × Pattern N S, ℝ))
    (hw : Tendsto r atTop atTop)
    (hrate : Tendsto (fun n => B n - 2 * Real.log (r n : ℝ)) atTop atBot)
    (hC : ‖D‖ ≤ C) (hμ : Tendsto μ atTop (𝓝 ν))
    (hs : ∀ᶠ n in atTop, (0 ≤ B n ∧
      (∀ z : ℂ, |z.re| ≤ (r n : ℝ) → DifferentiableAt ℂ (f n) z) ∧
      (∀ z : ℂ, |z.re| ≤ (r n : ℝ) → ‖f n z‖ ≤ C * Real.exp (B n * |z.re|))) ∧
      ∀ j < r n / 2, f n (halfIndex j) = reading (μ n) k D j ∧
        f n (-(halfIndex j : ℂ)) = reading (μ n) k D (-(j : ℤ) - 1)) :
    reading ν k D 0 = reading ν k D 1 := by
  have hp := samples_of_readings (f := f) k D (fun j => j) hw hrate hC hμ
    (hs.mono fun _ h => ⟨h.1, fun j hj => (h.2 j hj).1⟩)
  have hq : Samples r B C (fun n z => f n (-z))
      (fun j => reading ν k D (-(j : ℤ) - 1)) := by
    refine samples_of_readings k D (fun j => -(j : ℤ) - 1) hw hrate hC hμ ?_
    filter_upwards [hs] with n hn
    refine ⟨⟨hn.1.1, ?_, ?_⟩, fun j hj => (hn.2 j hj).2⟩
    · intro z hz
      exact (hn.1.2.1 (-z) (by simpa using hz)).comp z differentiableAt_id.neg
    · intro z hz
      simpa using hn.1.2.2 (-z) (by simpa using hz)
  obtain ⟨_, ha, _⟩ := hp.exists_constant hq
  simpa only [Nat.cast_zero, Nat.cast_one] using (ha 0).trans (ha 1).symm

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
end
