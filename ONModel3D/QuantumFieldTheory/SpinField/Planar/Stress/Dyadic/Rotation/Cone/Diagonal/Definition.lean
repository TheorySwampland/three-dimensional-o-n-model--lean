module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Definition

/-! # Two diagonal coordinates and the squared centered differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Spectrum (HalfWord along)

abbrev Table := ℤ → ℤ → ℝ

def difference (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  f (n+2) - 4*f (n+1) + 6*f n - 4*f (n-1) + f (n-2)

def repair (c : Table) (s t : ℤ) : ℝ :=
  difference (fun i => difference (c i) t) s

def wave (n : ℤ) (q : ℝ) : ℂ :=
  Complex.exp (-(n:ℂ)*q*Complex.I)

def fourier (c : Table) (q p : ℝ) : ℂ :=
  ∑' x : ℤ × ℤ, (c x.1 x.2 : ℂ) * wave x.1 q * wave x.2 p

def diagonal (c : Table) (a s t : ℤ) : ℝ := c (a+s+t) (s-t)

/-- Unfold the even and odd classes onto the original grid. -/
def d (c : Table) (n j : ℤ) : ℝ :=
  repair (diagonal c ((n+j)%2)) ((n+j)/2) ((n-j)/2)

def axial (ν : Grid.Law) (t i : Fin 3) (w : HalfWord t) (n j : ℤ) : ℝ :=
  ∫ σ, w.read (σ ∘ axisReflection t 0) *
    w.read (moveSpin (along t n + along i j) σ) ∂ν.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
