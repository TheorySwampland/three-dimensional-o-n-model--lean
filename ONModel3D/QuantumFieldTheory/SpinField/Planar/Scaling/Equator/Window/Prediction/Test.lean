module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Definition

/-! Elementary operations on bounded tests and the matched posterior identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat MeasureTheory

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

theorem Test.add (h : Test X A) (g : Test Y B) : Test (fun ω => X ω + Y ω) (A+B) :=
  ⟨h.meas.add g.meas, fun ω =>
    (abs_add_le _ _).trans (add_le_add (h.bound ω) (g.bound ω))⟩

theorem Test.const (Ω : Type) [MeasurableSpace Ω] (a : ℝ) : Test (fun _ : Ω => a) |a| :=
  ⟨measurable_const, fun _ => le_rfl⟩

theorem Test.const_mul (h : Test X A) (a : ℝ) : Test (fun ω => a * X ω) (|a| * A) :=
  (Test.const Ω a).mul h

theorem Test.div (h : Test X A) (a : ℝ) : Test (fun ω => X ω / a) (A / |a|) :=
  ⟨h.meas.div_const a, fun ω => by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (h.bound ω) (abs_nonneg _)⟩

theorem Test.mono (h : Test X A) (hab : A ≤ B) : Test X B :=
  ⟨h.meas, fun ω => (h.bound ω).trans hab⟩

theorem Test.prod (h : Test X A) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hg : Test Y B) : Integrable (fun ω => X ω * Y ω) ν := (h.mul hg).integrable ν

theorem mean_mul_density (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (X : Ω → ℝ) (z : ι → ℝ) :
    mean μ W X z * density μ W 1 z = ∫ ω, X ω * pdf 1 (W ω) z ∂μ := by
  rw [mean, integral_post μ hW zero_lt_one, div_mul_cancel₀ _ (density_pos μ hW zero_lt_one _).ne']

theorem mean_const_mul (μ : Measure Ω) (W : Ω → ι → ℝ) (X : Ω → ℝ)
    (c : ℝ) (z : ι → ℝ) :
    mean μ W (fun ω => c * X ω) z = c * mean μ W X z :=
  integral_const_mul _ _

theorem moment_const_mul (μ : Measure Ω) (W : Ω → ι → ℝ) (X : Ω → ℝ)
    (c : ℝ) (p : ℕ) :
    moment μ W (fun ω => c * X ω) p = |c|^p * moment μ W X p := by
  unfold moment
  simp only [mean_const_mul, abs_mul, mul_pow, integral_const_mul]

theorem Test.read_mul (hX : Test X A) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) {F : (ι → ℝ) → ℝ} (hf : Test F B) :
    (∫ u, F (read W 1 u) * X u.1 ∂μ.prod (noise ι)) =
      ∫ z, F z * mean μ W X z ∂observed μ W 1 := by
  have ht : Test (fun u : Ω × (ι → ℝ) => F (read W 1 u) * X u.1) (B*A) :=
    Test.mul ⟨hf.meas.comp (measurable_read hW 1), fun _ => hf.bound _⟩
      ⟨hX.meas.comp measurable_fst, fun _ => hX.bound _⟩
  have hi := integral_read_eq_integral_post (μ := μ) hW zero_lt_one
    (f := fun u => F u.2 * X u.1) ((hf.meas.comp measurable_snd).mul
      (hX.meas.comp measurable_fst)) (ht.integrable _)
  simpa only [integral_const_mul, mean] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
