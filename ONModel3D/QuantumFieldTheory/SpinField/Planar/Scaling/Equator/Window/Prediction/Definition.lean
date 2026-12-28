module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes

/-! Moments of a bounded observable conditional on a matched finite Gaussian reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat MeasureTheory

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

def mean (μ : Measure Ω) (W : Ω → ι → ℝ) (X : Ω → ℝ) (z : ι → ℝ) : ℝ :=
  ∫ ω, X ω ∂post μ W 1 z

def moment (μ : Measure Ω) (W : Ω → ι → ℝ) (X : Ω → ℝ) (p : ℕ) : ℝ :=
  ∫ z, |mean μ W X z| ^ p ∂observed μ W 1

/-- A bounded real observable, with its uniform bound recorded. -/
structure Test (X : Ω → ℝ) (A : ℝ) : Prop where
  meas : Measurable X
  bound : ∀ ω, |X ω| ≤ A

theorem Test.integrable (h : Test X A) (ν : Measure Ω) [IsFiniteMeasure ν] : Integrable X ν :=
  Integrable.of_bound h.meas.aestronglyMeasurable A (.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    exact h.bound ω)

theorem Test.mul (h : Test X A) (g : Test Y B) : Test (fun ω => X ω * Y ω) (A * B) :=
  ⟨h.meas.mul g.meas, fun ω => by
    rw [abs_mul]
    exact mul_le_mul (h.bound ω) (g.bound ω) (abs_nonneg _) ((abs_nonneg _).trans (h.bound ω))⟩

theorem Test.pow (h : Test X A) (n : ℕ) : Test (fun ω => X ω ^ n) (A ^ n) :=
  ⟨h.meas.pow_const _, fun ω => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.bound ω) _⟩

theorem Test.sub (h : Test X A) (g : Test Y B) : Test (fun ω => X ω - Y ω) (A+B) :=
  ⟨h.meas.sub g.meas, fun ω =>
    (abs_sub _ _).trans (add_le_add (h.bound ω) (g.bound ω))⟩

theorem Test.abs (h : Test X A) : Test (fun ω => |X ω|) A :=
  ⟨by simpa only [Real.norm_eq_abs] using h.meas.norm, fun ω => (abs_abs _).le.trans (h.bound ω)⟩

theorem Test.forecast (h : Test X A) (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W) :
    Test (mean μ W X) A := by
  refine ⟨(continuous_post_mean (A := fun _ : ι → ℝ => W)
    (fun _ => hW) (fun _ => continuous_const) continuous_id zero_lt_one
    (h.integrable μ)).measurable, fun z => ?_⟩
  have := probability_post μ hW zero_lt_one z
  have hu := norm_integral_le_of_norm_le_const (μ := post μ W 1 z)
    (f := X) (C := A) (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.bound ω)
  simpa only [mean, Real.norm_eq_abs, probReal_univ, mul_one] using hu

theorem Test.moment_le (h : Test X A) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) (p : ℕ) : moment μ W X p ≤ A ^ p := by
  have := probability_observed μ hW 1
  have ht := ((h.forecast μ hW).abs.pow p)
  have hu := norm_integral_le_of_norm_le_const (μ := observed μ W 1)
    (f := fun z => |mean μ W X z| ^ p) (C := A ^ p)
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact ht.bound z)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at hu
  exact (le_abs_self _).trans hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
