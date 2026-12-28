module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Definition

/-! Transverse responses and orthogonal fields for the finite annulus pressure test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

def tilt (W : (↥Ω → Circle) → ℝ) (l u : Site → ℝ) : (↥Ω → Circle) → ℝ :=
  Dose.weight W l * fun z => Real.exp (∑ i, u i.val * XY.im (z i))

def U (W : (↥Ω → Circle) → ℝ) (H u : Site → ℝ) (i : ↥Ω) : ℝ :=
  ∑ j : ↥Ω, u j.val * Dose.K W H i j

def cross (W : (↥Ω → Circle) → ℝ) (H v u : Site → ℝ) : ℝ :=
  ∑ i : ↥Ω, v i.val * U W H u i

def W {R : ℕ} (o : ↥(Pressure.volume R)) : (↥(Pressure.volume R) → Circle) → ℝ :=
  induced betaChi o (Pressure.left R)

def u (R : ℕ) (t : ℝ) (x : Site) : ℝ := if x ∈ Pressure.inner R then t else 0
def v (R : ℕ) (t : ℝ) (x : Site) : ℝ := if x ∈ Pressure.seam R then t else 0

def Small (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop,
    ∃ w : Site → ℝ, Pressure.Profile ν K R w ∧ ∀ o : ↥(Pressure.volume R),
      ∀ t : ℝ, 0 < t → cross (W o) (u R t + v R t + w) (v R t) (u R t) ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
