module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Weak

/-! Pairing at a magnetic center inside the unit sphere. The exterior
coordinates are parameterized by the positions of a radial magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT

variable {n : ℕ}

/-- Normalization of the reflected magnetic word. -/
def radialFactor (Δ : ℝ) (x : Config 2 n) : ℝ :=
  (∏ k, radius (x k) ^ (2*Δ))⁻¹

/-- Matrix polarization at `u` and a magnetic point at zero. -/
def correlator (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) (u : Point 2) (x : Config 2 n) : ℝ :=
  radialFactor Δ x * G (n+2) (Fin.cons (.inr A) (Fin.cons (.inl i) (.inl ∘ l)))
    (Fin.cons u (Fin.cons 0 (inversion ∘ x)))

/-- A magnetic center with its displacement left variable. -/
def magnet (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2) (u : Point 2) (x : Config 2 n) : ℝ :=
  radialFactor Δ x * G (n+1) (Fin.cons (.inl i) (.inl ∘ l)) (Fin.cons u (inversion ∘ x))

/-- Infinitesimal rotation of the frame of an interior special conformal motion. -/
def specialFrame (u : Point 2) (j : Fin 3) : Tensor :=
  (2 : ℝ) • (Matrix.vecMulVec u (axis j) - Matrix.vecMulVec (axis j) u)

def specialField (u : Point 2) (j : Fin 3) : Point 2 :=
  (2 * u j) • u - (radius u)^2 • axis j

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
