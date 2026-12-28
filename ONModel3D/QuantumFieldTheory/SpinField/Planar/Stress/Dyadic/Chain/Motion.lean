module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Definition

/-!
# Rigid velocities and oriented fluxes

A rigid velocity is stored in a fixed frame as its velocity at zero and
its axial vector. Both the sensor response and the chain evaluate this
same velocity at the position of interest.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

abbrev Motion := Point 2 × Point 2
abbrev Jet := Point 2 → Motion
abbrev Flux := Point 2 → Point 2 → Point 2 → ℝ

def velocity (X : Motion) (x : Point 2) : Point 2 := X.1 + x ⨯₃ X.2

def translation (t : Point 2) : Motion := (t, 0)

def rotation (o a : Point 2) : Motion := (-(o ⨯₃ a), a)

def bracket (X Y : Motion) : Motion := (X.2 ⨯₃ Y.1 - Y.2 ⨯₃ X.1, X.2 ⨯₃ Y.2)

def centroid (x y z : Point 2) : Point 2 := (1 / 3 : ℝ) • (x + y + z)

/-- Oriented triangle integral of a rigid velocity. -/
def rigidFlux (X : Motion) (x y z : Point 2) : ℝ :=
  (velocity X (centroid x y z) ⬝ᵥ ((y - x) ⨯₃ (z - x))) / 2

/-- Cancellation on tetrahedra, including degenerate ones. -/
structure ClosedFlux (I : Flux) : Prop where
  swap_first : ∀ x y z, I y x z = -I x y z
  swap_last : ∀ x y z, I x z y = -I x y z
  closed : ∀ x y z t, I y z t - I x z t + I x y t - I x y z = 0

/-- Local bounds for the jet and the oriented flux of a Taylor term
of degree `k + 1`. The translation is measured at the Taylor center. -/
structure LocalBound (J : Jet) (I : Flux) (o : Point 2) (r B : ℝ) (k : ℕ) : Prop where
  rotation : ∀ x, ‖x - o‖ ≤ r → ‖(J x).2‖ ≤ B * r ^ k
  translation : ∀ x, ‖x - o‖ ≤ r → ‖(J x).1 + o ⨯₃ (J x).2‖ ≤ B * r ^ (k+1)
  flux : ∀ x y z, ‖x - o‖ ≤ r → ‖y - o‖ ≤ r → ‖z - o‖ ≤ r →
    |I x y z| ≤ B * r ^ (k+3)

/-- A flux computed from a potential along each directed edge. -/
def edgeFlux (H : Point 2 → Point 2 → ℝ) : Flux :=
  fun x y z => H y z - H x z + H x y

theorem edgeFlux_closed {H : Point 2 → Point 2 → ℝ} (h : ∀ x y, H y x = -H x y) :
    ClosedFlux (edgeFlux H) where
  swap_first x y z := by simp only [edgeFlux]; rw [h x y]; ring
  swap_last x y z := by simp only [edgeFlux]; rw [h y z]; ring
  closed x y z t := by simp only [edgeFlux]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
