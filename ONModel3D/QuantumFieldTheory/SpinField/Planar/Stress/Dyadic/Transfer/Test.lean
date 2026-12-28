module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# Unit tests for the free prediction

Even for unbounded integrable readings the supremum over signed wall
tests is attained. Its maximizer is the sign of the Gibbs prediction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open StatisticalMechanics NonGaussian MeasureTheory ProbabilityTheory Filter

structure WallTest (r : ℕ) (d : Observable) : Prop where
  measurable : Measurable d
  support : DependsOn d (cubeWall r : Set Site)
  unit : ∀ σ, |d σ| ≤ 1

variable {r : ℕ} {d X : Observable}

/-- A single strict interior update fixes the law. It need not be a
Gibbs state for other regions. -/
abbrev PreservesWall (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : Prop :=
  wallKernel r ∘ₘ ν.toMeasure = ν.toMeasure

def wallReading (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (r : ℕ) : ℝ :=
  ∫ σ, |gibbsAverage (box (r - 1)) X σ| ∂ν.toMeasure

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem preservesWall_state (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) : PreservesWall ν r :=
  (gibbs_iff_specification betaChi ν).mp (free_isGibbs hν) _

theorem PreservesWall.integral (hw : PreservesWall ν r) (hi : Integrable X ν.toMeasure) :
    (∫ σ, X σ ∂ν.toMeasure) = ∫ σ, gibbsAverage (box (r - 1)) X σ ∂ν.toMeasure := by
  have hk : Integrable X (wallKernel r ∘ₘ ν.toMeasure) := by rwa [hw]
  have he := integral_specification betaChi (box (r - 1)) ν hk
  rw [hw] at he
  exact he

theorem PreservesWall.integrable (hw : PreservesWall ν r) (hi : Integrable X ν.toMeasure) :
    Integrable (gibbsAverage (box (r - 1)) X) ν.toMeasure := by
  have hk : Integrable X (wallKernel r ∘ₘ ν.toMeasure) := by rwa [hw]
  rw [Measure.comp_eq_comp_const_apply] at hk
  exact hk.integral_comp

theorem WallTest.resample (hd : WallTest r d) (hw : PreservesWall ν r) (hX : Measurable X)
    (hi : Integrable X ν.toMeasure) :
    (∫ σ, X σ * d σ ∂ν.toMeasure) =
      ∫ σ, gibbsAverage (box (r - 1)) X σ * d σ ∂ν.toMeasure := by
  have hh : Integrable (fun σ => X σ * d σ) ν.toMeasure :=
    hi.mul_bdd hd.measurable.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hd.unit σ)
  rw [hw.integral hh]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage (box (r - 1)) (fun τ => X τ * d τ) σ = _
  have hY : Measurable (fun τ => X τ * d τ) := hX.mul hd.measurable
  simp only [gibbsAverage_finite hX, gibbsAverage_finite hY,
    ← integral_patternLaw, WallGate.wall_fill hd.support, integral_mul_const]

theorem WallTest.le_reading (hd : WallTest r d) (hw : PreservesWall ν r) (hX : Measurable X)
    (hi : Integrable X ν.toMeasure) :
    |∫ σ, X σ * d σ ∂ν.toMeasure| ≤ wallReading ν X r := by
  have hf := hw.integrable hi
  have hh := hf.mul_bdd hd.measurable.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hd.unit σ)
  rw [hd.resample hw hX hi, wallReading]
  refine abs_integral_le_integral_abs.trans (integral_mono hh.abs hf.abs ?_)
  intro σ
  change |gibbsAverage (box (r - 1)) X σ * d σ| ≤ _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hd.unit σ)

theorem PreservesWall.test (hw : PreservesWall ν r) (hr : 0 < r) (hX : Measurable X)
    (hi : Integrable X ν.toMeasure) (hs : DependsOn X (box r : Set Site)) :
    ∃ d : Observable, WallTest r d ∧ wallReading ν X r =
      ∫ σ, X σ * d σ ∂ν.toMeasure := by
  let Y := gibbsAverage (box (r - 1)) X
  let d : Observable := fun σ => if 0 ≤ Y σ then 1 else -1
  have hm : Measurable Y :=
    (StronglyMeasurable.integral_kernel (κ := wallKernel r) hX.stronglyMeasurable).measurable
  have hd : WallTest r d := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const hm)
      measurable_const measurable_const, ?_, ?_⟩
    · intro σ τ he
      have hw : Y σ = Y τ := wall_dependsOn hr hX hs he
      simp only [d, hw]
    intro σ
    unfold d
    split <;> simp
  refine ⟨d, hd, ?_⟩
  rw [hd.resample hw hX hi, wallReading]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change |Y σ| = Y σ * d σ
  unfold d
  split
  · rw [abs_of_nonneg (by assumption), mul_one]
  rw [abs_of_neg (lt_of_not_ge (by assumption)), mul_neg_one]

theorem WallTest.integral (hd : WallTest r d) (hr : 0 < r) (hX : Measurable X)
    (hi : Integrable X (freeCube r).toMeasure) :
    (∫ σ, X σ * d σ ∂(freeCube r).toMeasure) =
      ∫ σ, gibbsAverage (box (r - 1)) X σ * d σ ∂(freeCube r).toMeasure :=
  hd.resample (wallKernel_preserves hr) hX hi

theorem WallTest.le_prediction (hd : WallTest r d) (hr : 0 < r) (hX : Measurable X)
    (hi : Integrable X (freeCube r).toMeasure) :
    |∫ σ, X σ * d σ ∂(freeCube r).toMeasure| ≤ prediction X r := by
  rw [prediction_wall hX]
  exact hd.le_reading (wallKernel_preserves hr) hX hi

theorem exists_wallTest (hr : 0 < r) (hX : Measurable X)
    (hi : Integrable X (freeCube r).toMeasure) (hs : DependsOn X (box r : Set Site)) :
    ∃ d : Observable, WallTest r d ∧ prediction X r =
      ∫ σ, X σ * d σ ∂(freeCube r).toMeasure := by
  rw [prediction_wall hX]
  exact PreservesWall.test (wallKernel_preserves hr) hr hX hi hs

theorem prediction_le_iff_wall (hr : 0 < r) (hX : Measurable X)
    (hi : Integrable X (freeCube r).toMeasure) (hs : DependsOn X (box r : Set Site)) {C : ℝ} :
    prediction X r ≤ C ↔ ∀ d, WallTest r d →
      |∫ σ, X σ * d σ ∂(freeCube r).toMeasure| ≤ C := by
  refine ⟨fun h _ hd => (hd.le_prediction hr hX hi).trans h, fun h => ?_⟩
  obtain ⟨d, hd, he⟩ := exists_wallTest hr hX hi hs
  exact he.trans_le ((le_abs_self _).trans (h d hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
