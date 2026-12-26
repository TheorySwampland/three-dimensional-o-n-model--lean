module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition

/-! Split the failures at each face into a boundary layer and an interior
term. The latter is tested against the double charge at the visited site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open MeasureTheory NonGaussian Bridge Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.Directional (adjacent)

abbrev State := ProbabilityMeasure (SpinConfiguration 2)

def sink (R : ℕ) : Site := Pi.single 0 ((3 * R : ℕ) : ℤ)

def depth (R : ℕ) (e : Side) (y : Site) : ℕ := (level 0 R e - y e.1).natAbs

def transverse (y : Site) : ℕ := max (y 1).natAbs (y 2).natAbs

variable (ν : State)

def visit (R : ℕ) (y : Site) : ℝ := fourPoint ν 0 (sink R) y y

def shallow (R l : ℕ) (e : Side) : ℝ :=
  ∑ x ∈ box R, ∑ y ∈ adjacent x, if depth R e y ≤ l then
    (twoPoint ν x - twoPoint ν (mirror R e x)) * twoPoint ν (mirror R e y - y) *
      twoPoint ν (sink R - y) else 0

def deep (R l : ℕ) (e : Side) : ℝ :=
  ∑ y ∈ box R, if l < depth R e y then
    twoPoint ν (mirror R e y - y) * visit ν R y else 0

def Cut : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ R : ℕ, 16 ≤ R → ∀ t s η : Site → ℝ,
    0 ≤ t → t ≤ 1 → (∀ x ∉ box R, t x = 0) →
    0 ≤ s → 0 ≤ η → s 0 = 0 → (∀ x ∉ box R, η x = 0) →
    (∀ x, 1 - t x ≤ s x + η x) →
    Threshold.axial ν (3*R) ≤ C * (∑ x ∈ box R, ∑ y ∈ adjacent x,
      inside R t x * s y * twoPoint ν (sink R - y)) +
      D * ∑ y ∈ box R, η y * visit ν R y

def Split : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R →
    Threshold.axial ν (3*R) ≤ ∑ e : Side, (C * shallow ν R l e + D * deep ν R l e)

def Boundary : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R → ∀ e : Side,
    shallow ν R l e ≤ C * prefixMaximum ν R ^ 3 /
      (R : ℝ) ^ (3/2 : ℝ) * Real.sqrt ((l : ℝ) / R)

def Interior : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R → ∀ e : Side,
    deep ν R l e ≤ C * (prefixMaximum ν R ^ 3 /
      (R : ℝ) ^ (3/2 : ℝ) * Real.sqrt ((l : ℝ) / R) +
      prefixMaximum ν R ^ 2 * Real.sqrt ((R : ℝ) / l) * Qualification.amplitude ν l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
end
