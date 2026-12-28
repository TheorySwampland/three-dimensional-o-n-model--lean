module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple

/-! # Pointwise rotation estimates for magnetic moments on centered cells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

/-- Round to nearest with ties away from zero. This convention commutes
with every signed permutation, including on the cell boundaries. -/
def nearest (s : ℝ) : ℤ := if s < 0 then -⌊-s + 1/2⌋ else ⌊s + 1/2⌋

def site (R : ℝ) (x : Point 2) : Site := fun j => nearest (R * x j)

/-- Unit for the piecewise constant spin field, before integrating in
macroscopic coordinates. -/
def magneticUnit (ν : Law) (R : ℝ) : ℝ := R ^ 3 * Grid.normalization ν R

variable {n : ℕ}

def pointMoment (ν : Law) (R : ℝ) (l : Fin n → Fin 2) (x : Config 2 n) : ℝ :=
  magneticUnit ν R ^ n * spinMoment ν l (site R ∘ x)

def Separated (t : Fin 3) (r : ℝ) (x : Config 2 n) : Prop :=
  ∀ i j, i ≠ j → r ≤ |x i t - x j t|

/-- Estimate at both ends of a rotation. No separation is needed at
intermediate angles. The order cutoff is exclusive. -/
def PointBound (ν : Law) (R N : ℝ) (m : ℕ) (g : SpinGroup 3) (t : Fin 3) : Prop :=
  ∀ n < m, ∀ (l : Fin n → Fin 2) (x : Config 2 n),
    Separated t (Real.exp (-(N^6))) x →
    Separated t (Real.exp (-(N^6))) (turn g ∘ x) →
    |pointMoment ν R l (turn g ∘ x) - pointMoment ν R l x| ≤ Real.exp (-(N^8))

variable {t j : Fin 3}

def plane (h : t ≠ j) (θ : ℝ) : SpinGroup 3 :=
  Unitary.linearIsometryEquiv.symm (Critical.planeRotation (N := 3) h θ)

theorem turn_plane (h : t ≠ j) (θ : ℝ) (x : Point 2) :
    turn (plane h θ) x = (Critical.planeRotation (N := 3) h θ (WithLp.toLp 2 x)).ofLp := by
  change (Unitary.linearIsometryEquiv (Unitary.linearIsometryEquiv.symm (Critical.planeRotation (N := 3) h θ))
    (WithLp.toLp 2 x)).ofLp = _
  rw [MulEquiv.apply_symm_apply]

theorem turn_plane_first (h : t ≠ j) (θ : ℝ) (x : Point 2) :
    turn (plane h θ) x t = Real.cos θ * x t + Real.sin θ * x j := by
  rw [turn_plane]
  exact planeRotation_first (N := 3) h θ (WithLp.toLp 2 x)

theorem turn_plane_second (h : t ≠ j) (θ : ℝ) (x : Point 2) :
    turn (plane h θ) x j = Real.cos θ * x j - Real.sin θ * x t := by
  rw [turn_plane]
  exact planeRotation_second (N := 3) h θ (WithLp.toLp 2 x)

def PlaneBound (ν : Law) (R N : ℝ) (m : ℕ) : Prop :=
  ∀ (t j : Fin 3) (h : t ≠ j) (θ : ℝ), PointBound ν R N m (plane h θ) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
