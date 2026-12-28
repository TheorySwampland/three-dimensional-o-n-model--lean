module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Factor

/-! One or two cluster records in the same finite free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}

/-- The test reads a window in an observed area. The remaining graph is
allowed to see the spins on the wall of this area. -/
structure Side where
  area : Finset Site
  window : Finset Site
  wall : Finset Site

structure Ready (o : ↥Ω) (s : Side) : Prop where
  inside : s.area ⊆ Ω
  window : s.window ⊆ s.area
  wall : s.wall ⊆ s.area
  nonempty : (region Ω s.area).Nonempty
  boundary : Uncolored.Boundary (region Ω s.area) (first o) (last o)
    (XY.freeCoupling betaChi Ω Ω) (region Ω s.wall)

structure Remote (o : ↥Ω) (s t : Side) : Prop where
  disjoint : Disjoint (region Ω s.area) (region Ω t.area)
  separate : Affinity.Separate (region Ω s.area) (region Ω t.area)
    (first o) (last o) (XY.freeCoupling betaChi Ω Ω)

abbrev Angles (Ω : Finset Site) := ↥Ω → Circle

def Reads (s : Side) (F : Angles Ω → ℝ) : Prop :=
  ∀ a b, (∀ i ∈ region Ω s.window, a i = b i) → F a = F b

def copies (Ω : Finset Site) : ℝ := (Fintype.card (↥Ω → Bool) : ℝ) ^ 2

theorem copies_pos (Ω : Finset Site) : 0 < copies Ω :=
  pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _

variable (o : ↥Ω)

def total := ∫ z, induced betaChi o Ω z ∂XY.product ↥Ω

theorem total_positive : 0 < total o :=
  total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)

variable (s t : Side)

def signs (ω : BondState s.area) (i : Fin 2) := Cluster.q o s.window ω i

def reading (F : Angles Ω → ℝ) (ω : BondState s.area) (a : Angles Ω) : Pattern.Test ↥Ω :=
  Cluster.read o s.window s.wall ω F a

/-- One-side density including its signed observation, normalized by
the free partition function and the size of the sign table. -/
def value (F : Angles Ω → ℝ) (ω : BondState s.area) (a : Angles Ω) :=
  Cluster.inner o ω a * Pattern.single (region Ω s.area) (first o) (last o)
    (XY.freeCoupling betaChi Ω Ω) a (signs o s ω 0) (signs o s ω 1) (reading o s F ω a) /
      (copies Ω * total o)

def mass (ω : BondState s.area) (a : Angles Ω) :=
  Pin.mass (region Ω s.area) (first o) (last o) (XY.freeCoupling betaChi Ω Ω)
    a (signs o s ω 0) (signs o s ω 1)

/-- Each active cluster costs a factor of four. Averaging over all signs
before adding the family prevents a loss in the number of tests. -/
def price (F : Angles Ω → ℝ) (ω : BondState s.area) (a : Angles Ω) :=
  Cluster.inner o ω a * (4 ^ (Tail.count s.window s.wall ω + 1) *
    Pattern.mean (reading o s F ω a) * mass o s ω a) / (copies Ω * total o)

/-- The two records are integrated independently against two copies of
product Haar measure. Only one partition function is present. -/
def both (F G : Angles Ω → ℝ) (ω : BondState s.area) (ξ : BondState t.area)
    (a b : Angles Ω) :=
  Cluster.inner o ω a * Cluster.inner o ξ b *
    Pattern.pair (region Ω s.area) (region Ω t.area) (first o) (last o)
      (XY.freeCoupling betaChi Ω Ω) a b (signs o s ω 0) (signs o s ω 1)
      (signs o t ξ 0) (signs o t ξ 1) (reading o s F ω a) (reading o t G ξ b) /
        (copies Ω ^ 2 * total o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record
end
