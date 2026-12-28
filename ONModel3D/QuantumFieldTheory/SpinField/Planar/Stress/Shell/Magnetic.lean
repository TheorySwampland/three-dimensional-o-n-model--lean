module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-!
# Template predictions from the magnetic four-point function

The zero tensor extension supplies the positive radial pairing. All
nontrivial entries used in it have four scalar legs. The radial profile
converges by the magnetic shear bound, before a stress insertion or its
normalization has been chosen.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem magnetic_mirror_bound (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (c : Part) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ L : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ k : ℕ,
      2 * (16 * R.val) ≤ k → k ≤ L * (16 * R.val) →
        (k : ℝ) ^ 3 * mirror ν (template Δ B z R (polarization c)) k ≤ E :=
  template_mirror_bound_of_four hν hS h (magneticExtension_conformal hν hS h)
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) B c

theorem magnetic_estimate (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (c : Part) : TemplateEstimate ν Δ B z c :=
  ⟨initial hν hS h ht c, magnetic_mirror_bound hν hS h B c⟩

/-- The cubic shell estimate has no loss in the distance exponent. -/
theorem magnetic_cube (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (c : Part) : ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ k : ℕ,
      16 * R.val ≤ k → k ≤ L * (16 * R.val) →
      (k : ℝ)^3 * prediction (template Δ B z R (polarization c)) k ≤ A :=
  (magnetic_estimate hν hS h ht c).prediction_cube (detects hν ht) (predictionComparison ht)

/-- One constant for all fixed upper ratios and each nonnegative loss
exponent, with arbitrary real magnetic normalization. -/
theorem magnetic_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (c : Part) (hε : 0 ≤ ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℕ, ∀ᶠ R : ℕ+ in atTop,
      PredictionBound ε (16 * R.val) (L * (16 * R.val))
        (template Δ B z R (polarization c)) A :=
  (magnetic_estimate hν hS h ht c).predictionBound (detects hν ht)
    (predictionComparison ht) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
