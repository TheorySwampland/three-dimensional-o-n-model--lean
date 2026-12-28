module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Blend

/-! Regularized change of reference. The denominator has a positive
floor. The discarded fraction itself tests how much mass is lost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}

def discarded (a b y : ℝ) := a / (a + b * max 0 y)

theorem discarded_bound (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    discarded a b y ∈ Set.Icc (0:ℝ) 1 := by
  have hu := mul_nonneg hb.le (le_max_left (0:ℝ) y)
  exact ⟨div_nonneg ha.le (add_pos_of_pos_of_nonneg ha hu).le,
    (div_le_one (add_pos_of_pos_of_nonneg ha hu)).mpr (le_add_of_nonneg_right hu)⟩

theorem Piecewise.discard (hn : Piecewise h l j g B n) (ha : 0 < a) (hb : 0 < b) :
    Piecewise h l j g B (fun i σ => discarded a b (n i σ)) := by
  refine hn.combine hn (fun y _ => discarded a b y) ?_
    (fun y _ _ _ => discarded_bound ha hb y)
  exact continuous_const.div (continuous_const.add
    (continuous_const.mul (continuous_const.max continuous_fst))) (fun v =>
      (add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le (le_max_left _ _))).ne')

theorem Piecewise.mul (hm : Piecewise h l j g B m) (hn : Piecewise h l j g B n) :
    Piecewise h l j g B (fun i σ => m i σ * n i σ) := by
  refine hm.combine hn (· * ·) (continuous_fst.mul continuous_snd) fun _ hx _ hy => ?_
  exact ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

private theorem discard_eq (ha : 0 < a) (hb : 0 < b) {y : ℝ} (hy : 0 ≤ y) :
    b * (y * discarded a b y) = a * (1 - discarded a b y) := by
  have ht := add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hy)
  rw [discarded,max_eq_right hy]
  field_simp
  ring

variable {μ : Measure Spin} [IsProbabilityMeasure μ] {U W Z : Reading}

theorem Valid.complement (hu : Valid U) : Valid (fun σ => 1 - U σ) :=
  ⟨measurable_const.sub hu.1,fun σ =>
    ⟨sub_nonneg.mpr (hu.2 σ).2,sub_le_self _ (hu.2 σ).1⟩⟩

theorem discarded_small (ha : 0 < a) (hb : 0 < b) (hw : Valid W) (hu : Valid U)
    (he : ∀ σ, U σ = discarded a b (W σ)) :
    b * (∫ σ, W σ * U σ ∂μ) ≤ a := by
  have ht := integral_mono (((hw.mul hu).int μ).const_mul b)
    (integrable_const a) fun σ => by
      change b * (W σ * U σ) ≤ a
      rw [he σ,discard_eq ha hb (hw.2 σ).1]
      exact mul_le_of_le_one_right ha.le
        (sub_le_self _ (discarded_bound ha hb _).1)
  rwa [integral_const_mul,integral_const,probReal_univ,one_smul] at ht

omit [IsProbabilityMeasure μ] in
theorem discarded_change (ha : 0 < a) (hb : 0 < b) (hw : Valid W)
    (he : ∀ σ, U σ = discarded a b (W σ)) (Z X : Reading) (C : ℝ) :
    C * (∫ σ, Z σ * ((1 - U σ) * X σ) ∂μ) =
      (C/a) * (b * (∫ σ, W σ * (Z σ * U σ * X σ) ∂μ)) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change C * (Z σ * ((1 - U σ) * X σ)) =
    C/a * (b * (W σ * (Z σ * U σ * X σ)))
  have ht : b * (W σ * U σ) = a * (1 - U σ) := by
    rw [he σ,discard_eq ha hb (hw.2 σ).1]
  calc
    _ = C/a * (a * (1-U σ)) * Z σ * X σ := by field_simp
    _ = _ := by rw [← ht]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
