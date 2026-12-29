module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
public import Mathlib.Analysis.Convex.Segment

/-! # A thin strip in the zero-time layer after a planar record

The narrow column is compared with the rest of the layer through the
following estimates. Lengths are counted in lattice steps, and every
threshold in the radius is uniform in the record and in the tested sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter Finset StatisticalMechanics QFTInfra.Foundation
open Critical NonGaussian Scaling
open UniqueCFT.Entropy (cmi)
open Window.Ramp (Panel truth)
open Window.Ramp.White (table)
open Prior.Sheet (Covered)
open Recovery.Strong.Magnetic (info)
open Stress.Fixed.Construction.Displacement
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- All sites lie in the zero-time layer. -/
def Flat (J : Finset Site) : Prop := ∀ x ∈ J, x 0 = 0

/-- Zero-time sites of a cube that are missing from the record. -/
def missing (J : Finset Site) (o : Site) (r : ℕ) : Finset Site :=
  (move o (box r)).filter fun x => x 0 = 0 ∧ x ∉ J

/-- A noisy panel in the shell between two cubes, at a positive fraction
of the scale from the exact record, separates the two sides. -/
def Relay (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ (k : ℕ) (b ε : ℝ), 0 < ε → ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ᶠ r : ℕ in atTop,
    ∀ (o : Site) (J : Finset Site), Covered k b J →
      ∃ Y : Panel, Y.Fits (move o (box (2*r)) \ move o (box r)) L ∧
        (∀ x ∈ Y.support, ∀ y ∈ J, c * r ≤ ‖x - y‖) ∧
        ∀ P Q : Finset Site, P ⊆ move o (box r) → Disjoint Q (move o (box (2*r))) →
          cmi (table hν (boxSum ν r)).H (truth P) (truth J ∪ Y.read) (truth Q) ≤ ε

/-- Two noisy panels on opposite sides of the layer are almost independent
after an exact record that misses few sites of the layer. The record is
only required to be dense inside a cube of size N times the scale. -/
def Hole (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ L c ε : ℝ, 0 < L → 0 < c → 0 < ε → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ᶠ r : ℕ in atTop,
    ∀ (o : Site) (J : Finset Site), o 0 = 0 → Flat J →
      ((missing J o (N*r)).card : ℝ) ≤ η * r^2 →
        ∀ Y Y' : Panel, Y.Fits ((move o (box r)).filter fun x => c * r ≤ (x 0 : ℝ)) L →
          Y'.Fits ((move o (box r)).filter fun x => (x 0 : ℝ) ≤ -(c * r)) L →
            cmi (table hν (boxSum ν r)).H Y.read (truth J) Y'.read ≤ ε

/-- A small cube is almost independent of the outside of a large one,
after an arbitrary planar record. -/
def Corner (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (o : Site) (J P Q : Finset Site), Flat J →
    P ⊆ move o (box r) → Disjoint Q (move o (box (m*r))) → Report.Layer.cmi ν J P Q ≤ ε

/-- Some moment above the first of the conditional information density
between a cube and the outside of its double, in the finite free cube. -/
def Moment : Prop := ∀ (k : ℕ) (b : ℝ), ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧ ∀ (n s : ℕ) (o : Site),
  1 ≤ s → move o (box (8*s)) ⊆ box n → ∀ J P Q : Finset Site, J ⊆ box n → Covered k b J →
    P ⊆ move o (box s) → Q ⊆ box n → Disjoint Q (move o (box (2*s))) →
    Disjoint P J → Disjoint Q J →
      Integrable (fun σ => |Prior.point (Plane.sample n) J P Q σ| ^ p) (Plane.sample n).toMeasure ∧
      (∫ σ, |Prior.point (Plane.sample n) J P Q σ| ^ p ∂(Plane.sample n).toMeasure) ≤ C

/-- The magnetic field near a line segment, in any direction, contains
no information about the whole field in the limit of small distance. -/
def Germ (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (S : LatticeFamily) (z : Spacing → Spacing) (a : ℕ → Spacing) (μ : FieldLaw 2),
    IsRawField S → Vanishing a → Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ) →
    μ.toMeasure ≠ Measure.dirac (0 : Field 2) →
    ∀ (p q : Point 2) (X : Field 2 → ℝ), Measurable X → (∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun h : ℝ => ∫ ω, ((μ.toMeasure[X | info (Metric.thickening h (segment ℝ p q))]) ω -
        ∫ η, X η ∂μ.toMeasure)^2 ∂μ.toMeasure) (𝓝[>] 0) (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
