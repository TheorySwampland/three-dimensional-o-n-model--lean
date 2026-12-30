module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Model

/-! Plane tests on the two sides of a magnetic table, in Euclidean coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial.Mirror (active values)
open QFTInfra.Foundation QFTInfra.CFT

variable {m n : ℕ} (L : Fin m → Letter) (B : Fin n → Letter)

/-- Concatenation in the order of the original two words. -/
def β : Fin (m+n) → Letter := Fin.append L B

def l (i : Fin (m+n)) : Fin 2 := (β L B i).color

/-- The first word is reflected in time and the second is shifted forward. -/
def Y (s : Fin m → ℝ) (t : Fin n → ℝ) (a b : ℝ) (y : Fin (m+n) → Plane) : Config 2 (m+n) :=
  fun i => place (Fin.append (fun j => -(a + s j)) (fun j => b + t j) i) (y i)

/-- Convert the original magnetic normalization to the unit axial kernel. -/
def wt (Q : FieldLaw 2) (L : Fin m → Letter) (B : Fin n → Letter) (y : Fin (m+n) → Plane) : ℝ :=
  Real.sqrt (line Q 1) ^ (m+n) * ∏ i, (β L B i).plane (y i)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t}

/-- The active Euclidean stress kernel of the time column, before Wick rotation. -/
def G (X : Column g) : ScalarStressKernel 2 (Fin 2) :=
  active (magneticExtension (normalizedKernel g.Q)) X.Δ (values X.tensor)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
