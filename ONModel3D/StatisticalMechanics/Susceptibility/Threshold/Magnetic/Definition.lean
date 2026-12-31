module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Parity
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Single

/-! Tests odd under both spin reversal and a transverse spatial reflection.
The induction measures the gap between the two radii. Its normalization
uses the actual magnetic two-point function at both radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Mesh.Grid (centered)
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Scaling.Thermal


structure Test (r : ℕ) (X : Observable) : Prop where
  base : Odd.Test r X (Direction.reflection 0)
  spin : ∀ σ τ : SpinConfiguration 2, (∀ x, (τ x).val = -(σ x).val) → X τ = -X σ

def Control (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : ℝ) (r s : ℕ) : Prop :=
  ∀ (X : Observable) (M : ℝ), Test r X → 0 < M → Detect.Displacement.Odd.moment β r X ≤ M^6 →
    mirror ν X s ≤ A * Direction.weight ν true r s * M

def Earlier (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : ℝ) (r s : ℕ) : Prop :=
  ∀ t l : ℕ, r ≤ t → 0 < t → t ≤ l → l-t < s-r → Control β ν A t l

def Resolves (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, k*r ≤ s →
    ∀ A : ℝ, 0 < A → U ≤ A → Earlier β ν A r s → ∀ X : Observable, Test r X →
      (∀ σ, |X σ| ≤ 1) → mirror ν X s ≤ A * Direction.weight ν true r s * η

/-- The two commuting projections onto the required odd subspaces. -/
def project (X : Observable) : Observable :=
  (1/2:ℝ) • Fold.skew ((1/2:ℝ) • (X - X ∘ PhaseDiagram.rotateConfig (LinearIsometryEquiv.neg ℝ)))

def Spread (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
    Test r X → (∀ σ, |X σ| ≤ 1) →
      ∃ Y ∈ Fold.polynomial ν n (4*r), Test (3*(4*r)) Y ∧
        Detect.Displacement.Odd.moment β (17*r)
          (Detect.Displacement.Report.wall β (17*r) (X-Y)) ≤ δ^6

def Detection (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, 0 < A → U ≤ A → Earlier β ν A r s →
      ∀ Y ∈ Fold.polynomial ν n r, Test (3*r) Y →
        mirror ν Y s ≤ A * Direction.weight ν true r s * η

def PairDetection (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, 0 < A → U ≤ A → Earlier β ν A r s →
      ∀ a b : ℕ, a ≤ n → b ≤ n → _root_.Odd (a+b) →
        mirror ν (Fold.both ν (3*r) (3*r) a b) s ≤ A * Direction.weight ν true r s * η

/-- Center only the even power. The odd power already has mean zero. -/
def factor (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2) (a : ℕ) :
    Observable :=
  if Even a then centered ν (Fold.signal ν r i (a/2)) else (Fold.window ν r i)^a

def separated (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) : Observable :=
  QFTInfra.LatticeMaximalCorrelation.shift (-Fold.offset l) (factor ν r 0 a) *
    QFTInfra.LatticeMaximalCorrelation.shift (Fold.offset l) (factor ν r 1 b)

def Motion (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ n z : ℕ, 0 < z → ∃ k : ℕ, ∃ C : ℝ, ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, k*r ≤ s →
    ∀ a b : ℕ, a ≤ n → b ≤ n → _root_.Odd (a+b) →
      mirror ν (Fold.skew (Fold.pair ν (3*r) (3*r) a b)) s ≤
        mirror ν (Fold.skew (separated ν (3*r) (16 * Fold.height z r) a b)) s +
          C * Direction.weight ν true r s

def Terminal (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ z : ℕ, 0 < z ∧ ∃ k : ℕ, ∀ᶠ r : ℕ in atTop,
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, 0 < A → Earlier β ν A r s →
      ∀ a b : ℕ, a ≤ n → b ≤ n → _root_.Odd (a+b) →
        mirror ν (Fold.skew (separated ν (3*r) (16 * Fold.height z r) a b)) s ≤
          A * Direction.weight ν true r s * η

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
end
