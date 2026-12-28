module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Result

/-!
# Starting both fixed stress calibrations

The intermediate and far shells are estimated using a uniform single-mirror
comparison. At a fixed ratio the magnetic four-point limit suffices.
The two resulting bounds use one common constant and one exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

variable {ε : ℝ}

/-- For the chosen cubic component the same number works for all
accuracy thresholds and all sufficiently large fixed scale ratios. -/
theorem Initial.templateStart {c : Part} (hi : Initial Δ B z c)
    (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hs : Detects ν) (hp : PredictionComparison IsBoundedObservable) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ TemplateStart ν Δ B z c ε C := by
  have he : TemplateEstimate ν Δ B z c := ⟨hi, template_mirror_bound hν hS h ht c⟩
  obtain ⟨C, hC, hpred⟩ := he.predictionBound hs hp hε
  exact ⟨C, hC, templateStart_of_prediction (Eventually.of_forall hpred)
    (template_antipodal_start hν hS h ht c)⟩

theorem templateStart_both (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hs : Detects ν) (hp : PredictionComparison IsBoundedObservable)
    (hi : ∀ c, Initial Δ B z c) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c, TemplateStart ν Δ B z c ε C := by
  obtain ⟨A, ha, hd⟩ := (hi .diagonal).templateStart hν hS h ht hs hp hε
  obtain ⟨D, _, hf⟩ := (hi .shear).templateStart hν hS h ht hs hp hε
  refine ⟨max A D, le_max_of_le_left ha, ?_⟩
  rintro (_ | _)
  · exact hd.mono_bound (le_max_left _ _)
  · exact hf.mono_bound (le_max_right _ _)

/-- Use the actual infinite-volume magnetic state in both antipodal tests. -/
theorem exists_calibrated (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hs : Detects ν) (hp : PredictionComparison IsBoundedObservable)
    (hi : ∀ c, Initial Δ B z c) (hε : 0 < ε)
    {C : ℝ} (hf : ∀ c, FiniteComparison ν Δ c ε C) :
    ∃ D, Calibrated ν Δ B z D := by
  obtain ⟨_, _, hstart⟩ := templateStart_both hν hS h ht hs hp hi hε.le
  exact exists_calibrated_of_comparison hε hf hstart

theorem templateStart_of_cost (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hs : Detects ν) {D : ℝ} (hD : 0 < D)
    (hd : ∀ᶠ r : ℕ in atTop, WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) D)
    (hε : 0 ≤ ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, TemplateStart ν Δ B z c ε C :=
  templateStart_both hν hS h ht hs (.of_cube hD hd) (initial_of_cost hν hS h hD hd) hε

/-- The standard curvature bound supplies the initial scale and all
comparisons between nested free predictions. -/
theorem templateStart (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hs : Detects ν) (hc : Current.BoundedTwist) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c, TemplateStart ν Δ B z c ε C :=
  templateStart_both hν hS h ht hs (predictionComparison hc) (initial hν hS h hc) hε

theorem templateStart_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hc : Current.BoundedTwist) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c, TemplateStart ν Δ B z c ε C :=
  templateStart_both hν hS h ht (detects hν hc) (predictionComparison hc) (initial hν hS h hc) hε

/-- A single constant works for all fixed upper scale ratios, with the
lower radius kept at sixteen times the width. -/
theorem template_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hc : Current.BoundedTwist) (c : Part) (hε : 0 ≤ ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℕ, ∀ᶠ R : ℕ+ in atTop,
      PredictionBound ε (16 * R.val) (L * (16 * R.val))
        (template Δ B z R (polarization c)) D := by
  have hu : TemplateEstimate ν Δ B z c :=
    ⟨initial hν hS h hc c, template_mirror_bound hν hS h ht c⟩
  exact hu.predictionBound (detects hν hc) (predictionComparison hc) hε

theorem exists_calibrated_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hc : Current.BoundedTwist) (hε : 0 < ε)
    {C : ℝ} (hf : ∀ c, FiniteComparison ν Δ c ε C) :
    ∃ D, Calibrated ν Δ B z D := by
  obtain ⟨_, _, hstart⟩ := templateStart_of_twist hν hS h ht hc hε.le
  exact exists_calibrated_of_comparison hε hf hstart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
