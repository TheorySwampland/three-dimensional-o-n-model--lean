module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Motion

/-!
# The two chains of rigid motions

The chains are given by their alternating values against covectors in
a fixed frame. A site derivative is converted to such a covector by
`globalProbe`. This representation retains the changing center of each
rotation in every evaluation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

/-- A unit derivative at a sensor, expressed in the global frame. -/
def globalProbe (x : Point 2) (b : Label) : Probe :=
  ((probe b).1, moment 0 x (probe b))

/-- Angular part of an origin-based covector on rotations about `z`. -/
def arm (z : Point 2) (p : Probe) : Point 2 := p.2 - p.1 ⨯₃ z

theorem arm_globalProbe (x z : Point 2) (b : Label) :
    arm z (globalProbe x b) = moment z x (probe b) := by
  simp only [arm, globalProbe, moment, sub_zero, map_sub, add_sub_assoc]

def triVolume (p q r : Probe) : ℝ := p.1 ⬝ᵥ (q.1 ⨯₃ r.1)

/-- Right inverse of the rigid bracket at one vertex. -/
def first (z : Point 2) (X : Motion) (p q : Probe) : ℝ :=
  X.2 ⬝ᵥ (arm z p ⨯₃ arm z q) +
    (q.1 ⬝ᵥ (velocity X z ⨯₃ arm z p) - p.1 ⬝ᵥ (velocity X z ⨯₃ arm z q)) / 2

/-- The symmetric part with two angular slots and one translation. -/
def polar (u b p : Point 2) : Point 2 :=
  (-(u ⬝ᵥ b) / 2) • p - (1 / 4 : ℝ) • ((b ⬝ᵥ p) • u + (u ⬝ᵥ p) • b)

def angular (z u b : Point 2) (p q r : Probe) : ℝ :=
  (arm z p ⨯₃ arm z q) ⬝ᵥ polar u b r.1 +
  (arm z q ⨯₃ arm z r) ⬝ᵥ polar u b p.1 +
  (arm z r ⨯₃ arm z p) ⬝ᵥ polar u b q.1

def axial (z w : Point 2) (p q r : Probe) : ℝ :=
  (vertex (arm z p) w q.1 r.1 + vertex (arm z q) w r.1 p.1 +
    vertex (arm z r) w p.1 q.1) / 4

/-- The edge chain includes the pure translation correction at the midpoint. -/
def second (x y : Point 2) (X : Motion) (p q r : Probe) : ℝ :=
  let u := y - x
  let m := center x y
  angular m u X.2 p q r + axial m (velocity X m ⨯₃ u) p q r -
    (u ⬝ᵥ u) * (u ⬝ᵥ X.2) / 12 * triVolume p q r

def centroidMotion (J : Jet) (x y z : Point 2) : Motion :=
  (1 / 3 : ℝ) • (J x + J y + J z)

def delta (J : Jet) (x y z : Point 2) : Motion :=
  (1 / 6 : ℝ) • ((J x - J z) + (J y - J z))

/-- Subtracting the two-point mean leaves opposite half-differences. -/
def two (J : Jet) (x y : Point 2) (p q : Probe) : ℝ :=
  (first x (J y - J x) p q + first y (J y - J x) p q) / 2

/-- Each edge uses its mean velocity less that of the whole face.
The remaining term is the flux defect. -/
def three (J : Jet) (I : Flux) (x y z : Point 2) (p q r : Probe) : ℝ :=
  second x y (delta J x y z) p q r +
  second y z (delta J y z x) p q r +
  second z x (delta J z x y) p q r +
  (rigidFlux (centroidMotion J x y z) x y z - I x y z) * triVolume p q r

def coefficient (J : Jet) (I : Flux) :
    ∀ n : ℕ, (Fin n → Point 2) → (Fin n → Label) → ℝ
  | 2, x, b => two J (x 0) (x 1) (globalProbe (x 0) (b 0)) (globalProbe (x 1) (b 1))
  | 3, x, b => three J I (x 0) (x 1) (x 2) (globalProbe (x 0) (b 0))
      (globalProbe (x 1) (b 1)) (globalProbe (x 2) (b 2))
  | _, _, _ => 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
