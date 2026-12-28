module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Cost

/-!
# The finite white report on the outer annulus
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

def band (r : ℕ) := box (3*r) \ box (2*r-1)

abbrev Index (r : ℕ) := ↥(band r) × Fin 2

/-- The parameter is the amplitude. Its square gives the precision
in units of the reciprocal point susceptibility at radius 6r. -/
def amplitude (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ) :=
  T / Real.sqrt (boxSum ν (2*(3*r)))

def signal (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (σ : SpinConfiguration 2) : Table (Index r) :=
  fun i => amplitude ν T r * (σ i.1.val).val i.2

theorem continuous_signal (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ) :
    Continuous (signal ν T r) :=
  continuous_pi fun i => continuous_const.mul (Fold.continuous_leg i.2 i.1.val)

theorem dilate (ν : ProbabilityMeasure (SpinConfiguration 2)) (T a : ℝ) (r : ℕ) :
    (fun σ => a • signal ν T r σ) = signal ν (a*T) r := by
  funext σ i
  simp only [signal,amplitude,Pi.smul_apply,smul_eq_mul]
  ring

/-- The channel has one independent standard real normal per site
and color, with no compression or binning. -/
def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (q : Table (Index r) → ℝ) : Observable :=
  Gaussian.smooth q ∘ signal ν T r

theorem value_test {T : ℝ} {q : Table (Index r) → ℝ} (hq : Gap.Report.Test q 1) :
    Gap.Report.Test (value ν T r q) 1 :=
  (Gaussian.smooth_test hq).comp (continuous_signal _ _ _).measurable

def Predict (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ T : ℝ, 0 < T ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
    Measurable X → DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
    ∃ q : Table (Index r) → ℝ, Gap.Report.Test q 1 ∧
      (∫ σ, |wall (2*r) X σ - value ν T r q σ|^2 ∂ν.toMeasure) ≤ d^2

/-- A positive excess moment suffices for each fixed strength. -/
def Price (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ p C : ℝ, 0 < p ∧ 1 ≤ C ∧
    ∀ᶠ r : ℕ in atTop, Gaussian.Moment ν.toMeasure (signal ν T r) p C

def noise : ProbabilityMeasure ℝ := ⟨Gaussian.normal,by infer_instance⟩

theorem noise_ac : noise.toMeasure ≪ volume :=
  ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
