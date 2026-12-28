module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Lattice
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Star

/-!
# A positive-field pressure test on a finite free annulus

The pressure ratio is written after clearing positive denominators.
The inner graph lives in the larger volume with zero couplings outside
it. A single field profile is used for the four partition functions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open LayerBridge.Twist (pinned)

variable {V : Type} [Fintype V] [DecidableEq V]

def Aligned (W : (V → Circle) → ℝ) (S T : Finset V) (k : ℝ) : Prop :=
  pinned (S ∪ T) W 1 * (∫ z, W z ∂XY.product V) ≤ k * pinned S W 1 * pinned T W 1

def soft (W : (V → Circle) → ℝ) (S : Finset V) (t : ℝ) : ℝ :=
  ∫ z, W z * Twist.star S id t 1 z ∂XY.product V

def Soft (W : (V → Circle) → ℝ) (S T : Finset V) (k : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → soft W (S ∪ T) t * (∫ z, W z ∂XY.product V) ≤
    k * soft W S t * soft W T t

def volume (R : ℕ) : Finset Site := box (128*R) \ box (R/8)
def left (R : ℕ) : Finset Site := box (8*R) \ box (R/8)
def inner (R : ℕ) : Finset Site := box R ∩ left R
def seam (R : ℕ) : Finset Site := cubeWall (8*R)
def outer (R : ℕ) : Finset Site := box (64*R) \ box (32*R)
def middle (R : ℕ) : Finset Site := box (6*R) \ box (2*R)

def field {Ω : Finset Site} (w : Site → ℝ) (z : ↥Ω → Circle) : ℝ :=
  Real.exp (∑ i, w i.val * XY.re (z i))

def source {R : ℕ} (o : ↥(volume R)) (w : Site → ℝ) : (↥(volume R) → Circle) → ℝ :=
  induced betaChi o (left R) * field w

def Profile (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : ℝ) (R : ℕ) (w : Site → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∀ x ∉ middle R, w x = 0) ∧ ∀ x, w x ≤ K / Report.unit ν R

def Small (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop,
    ∃ w : Site → ℝ, Profile ν K R w ∧ ∀ o : ↥(volume R),
      Aligned (source o w) (region (volume R) (inner R)) (region (volume R) (seam R)) (1+ε)

def SmallSoft (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop,
    ∃ w : Site → ℝ, Profile ν K R w ∧ ∀ o : ↥(volume R),
      Soft (source o w) (region (volume R) (inner R)) (region (volume R) (seam R)) (1+ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
