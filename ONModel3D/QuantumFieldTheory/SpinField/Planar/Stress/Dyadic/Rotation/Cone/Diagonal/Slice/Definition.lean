module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Parity
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-! # The positive interval and the one-sided transfer moments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

abbrev UnitInterval := Set.Icc (0:ℝ) 1

def monomial (n : ℕ) : C(UnitInterval,ℂ) :=
  ⟨fun u => (u.val : ℂ)^n,by fun_prop⟩

/-- The sequence of transverse Fourier coefficients has a positive-spectrum
moment representation after a finite initial segment. -/
def Tail (c : Table) : Prop :=
  ∃ (N : ℕ) (B : ℝ) (V : ℝ → C(UnitInterval,ℂ) →L[ℂ] ℂ),
    (∀ p, ‖V p‖ ≤ B) ∧ ∀ (n : ℕ) (p : ℝ),
      (∑' j : ℤ, (c ((N:ℤ)+n) j : ℂ) * wave j p) = V p (monomial n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
