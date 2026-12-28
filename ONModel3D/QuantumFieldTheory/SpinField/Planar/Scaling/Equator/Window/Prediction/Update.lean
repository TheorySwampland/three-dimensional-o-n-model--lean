module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Test

/-! An unrevealed coordinate has no effect on any posterior mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

variable {i : ι} {S : Ω → ℝ} {b : ℝ}

/-- The first table leaves this coordinate silent. The new table
uses the same unit Gaussian noise and adds one bounded signal. -/
structure Update (W W' : Ω → ι → ℝ) (i : ι) (S : Ω → ℝ) (b : ℝ) : Prop where
  before : Measurable W
  after : Measurable W'
  test : Test S 1
  old : ∀ ω, W ω i = 0
  new : ∀ ω, W' ω i = b * S ω
  same : ∀ ω j, j ≠ i → W' ω j = W ω j

def Ignores (i : ι) (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ z z', (∀ j, j ≠ i → z j = z' j) → F z = F z'

omit [Fintype ι] in
theorem Ignores.pow {F : (ι → ℝ) → ℝ} (h : Ignores i F) (n : ℕ) :
    Ignores i (fun z => F z ^ n) :=
  fun _ _ he => congrArg (· ^ n) (h _ _ he)

omit [MeasurableSpace Ω] [Fintype ι] in
theorem Ignores.read_eq {F : (ι → ℝ) → ℝ} (h : Ignores i F)
    (hs : ∀ ω j, j ≠ i → W' ω j = W ω j) (u : Ω × (ι → ℝ)) :
    F (read W' 1 u) = F (read W 1 u) :=
  h _ _ fun j hj => congrArg (· + (1 : ℝ) * u.2 j) (hs u.1 j hj)

theorem Ignores.observed_eq {F : (ι → ℝ) → ℝ} (h : Ignores i F) (μ : Measure Ω)
    (hf : Measurable F) (hw : Measurable W) (hw' : Measurable W')
    (hs : ∀ ω j, j ≠ i → W' ω j = W ω j) :
    (∫ z, F z ∂observed μ W' 1) = ∫ z, F z ∂observed μ W 1 := by
  rw [observed, observed, integral_map (measurable_read hw' _).aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_read hw _).aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall (h.read_eq hs))

theorem ignore_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (hi : ∀ ω, W ω i = 0) (X : Ω → ℝ) : Ignores i (mean μ W X) := by
  classical
  intro z z' hz
  let c := pdf 1 (0 : ι → ℝ) z' / pdf 1 (0 : ι → ℝ) z
  have hc : 0 < c := div_pos (pdf_pos zero_lt_one _ _) (pdf_pos zero_lt_one _ _)
  have he (ω) : pdf 1 (W ω) z' = pdf 1 (W ω) z * c := by
    unfold c
    rw [← mul_div_assoc, eq_div_iff (pdf_pos zero_lt_one _ _).ne']
    unfold pdf
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      rw [hi, Pi.zero_apply, mul_comm]
    · rw [hz j hj]
  rw [mean, mean, integral_post μ hW zero_lt_one, integral_post μ hW zero_lt_one]
  unfold density
  simp only [he, ← mul_assoc, integral_mul_const]
  exact (mul_div_mul_right _ _ hc.ne').symm

theorem Update.cross (u : Update W W' i S b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Test X A) {F : (ι → ℝ) → ℝ} (hf : Test F B) (hi : Ignores i F) :
    (∫ z, F z * mean μ W' X z ∂observed μ W' 1) =
      ∫ z, F z * mean μ W X z ∂observed μ W' 1 := by
  have he : Ignores i (fun z => F z * mean μ W X z) := by
    intro y z hy
    dsimp only
    rw [hi y z hy, ignore_mean μ u.before u.old X y z hy]
  rw [he.observed_eq μ (hf.meas.mul (h.forecast μ u.before).meas) u.before u.after u.same,
    ← h.read_mul μ u.after hf, ← h.read_mul μ u.before hf]
  exact integral_congr_ae (.of_forall fun v => congrArg (· * X v.1) (hi.read_eq u.same v))

theorem Update.cancel (u : Update W W' i S b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Test X A) :
    (∫ z, mean μ W X z ^ 15 * (mean μ W' X z - mean μ W X z) ∂observed μ W' 1) = 0 := by
  have := probability_observed μ u.after 1
  have hf := (h.forecast μ u.before).pow 15
  simp only [mul_sub]
  rw [integral_sub (hf.prod _ (h.forecast μ u.after)) (hf.prod _ (h.forecast μ u.before)),
    u.cross μ h hf ((ignore_mean μ u.before u.old X).pow _), sub_self]

theorem Update.mean_pow (u : Update W W' i S b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Test X A) (p : ℕ) :
    (∫ z, |mean μ W X z| ^ p ∂observed μ W' 1) = moment μ W X p := by
  have he : Ignores i (fun z => |mean μ W X z| ^ p) := by
    intro y z hy
    dsimp only
    rw [ignore_mean μ u.before u.old X y z hy]
  exact he.observed_eq μ ((h.forecast μ u.before).abs.pow p).meas u.before u.after u.same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
