module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Leap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Field.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Field.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pair.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source.Nonzero

/-!
# The functional of an extremal sequence is a source

All fields except the differences of a bond and the Ward identity are
filled here. These two enter as premises with the exact text of the
structure.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- Differences of any order in the position of one bond, for one functional. -/
def BondDifference (D : Functional.Word → ℝ) (g : ℝ) : Prop :=
  ∀ P, Functional.Magnetic P → Functional.Separated P → Even (Multiset.card P) → ∀ k : ℕ,
    ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (i : Fin 3) (z x h : Point 2) (R d : ℝ), d₀ ≤ d →
      ‖z‖ ≤ R → ‖x‖ ≤ R → d ≤ dist z x → 2 * k * ‖h‖ ≤ d →
        |Functional.difference k h
          (fun z => D (Functional.bondAt i z + Functional.shift x P)) z| ≤
            C * R ^ 2 * (max 1 ‖h‖ / d) ^ k * d ^ (-(2 + g))

/-- The Ward identity on a large box, for one functional. -/
def WardBound (D : Functional.Word → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : Point 2) (H : ℝ) (N : ℕ), 0 < p 0 → 2 * p 0 ≤ H →
    2 * |p 1| ≤ H → 2 * |p 2| ≤ H → ∀ (m : ℕ → ℝ) (b : ℝ),
    let w := Functional.spinAt 0 p + Functional.spinAt 0 (Functional.mirror p)
    (∀ s t, D (Functional.bondAt 0 ![0, s, t] + w) = 0) →
    (∀ i ≤ N, ∀ s t, |s| ≤ 2 ^ i * H → |t| ≤ 2 ^ i * H →
      (i = 0 ∨ 2 ^ i * H ≤ 2 * max |s| |t|) →
        |D (Functional.bondAt 0 ![H, s, t] + w)| ≤ m i) →
    (∀ s t r, 0 ≤ s → s ≤ H → |t| ≤ 2 ^ N * H → |r| = 2 ^ N * H →
      |D (Functional.bondAt 1 ![s, r, t] + w)| ≤ b ∧
        |D (Functional.bondAt 2 ![s, t, r] + w)| ≤ b) →
    |D (Functional.spinAt 0 (Functional.mirror p) + Functional.spinAt 1 p)| ≤
      C * (∑ i ∈ Finset.range (N + 1), (2 ^ i * H) ^ 2 * m i + 2 ^ N * H ^ 2 * b)

theorem bounded_bond (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    BoundedPrediction := (Gap.Screen.Period.boundedMirror hν ht).predictions hν ht

/-- The powers of the two decays are fixed by the state, not by the sequence. -/
theorem Extremal.source (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hd : ∀ g C, 1 < g → 0 < C → Gains ν g C → BondDifference (functional ν z a b r h) g)
    (hw : WardBound (functional ν z a b r h)) :
    ∃ g q : ℝ, Functional.Source (means ν z) (functional ν z a b r h) g q := by
  have hp := bounded_bond hν ht
  obtain ⟨g, C, hg, hC, hG⟩ := Moment.gain hν ht
  obtain ⟨θ, D, hθ, _, hD₀, hD⟩ := spin_profile hν hS hl ht
  have hm : Moves ν z a b r h := he.moves hν hS hl ht hp
  have hsh := fun w x => he.shift hν hS hl ht hp hG hg.le hC w x
  have hc := Field.current (z := z) he hν ht hp
  exact ⟨g, 2 * θ, {
    even_power := hg
    spin_power := by linarith only [hθ]
    shift := hsh
    flip := he.flip hν hS hl ht hp
    parity := fun w j hw _ hj => Field.parity hν hw hj
    continuous := fun n l => he.continuous hν hS hl ht hp (.inl ∘ l)
    three := he.three hν hS hl ht hp hG hg hC hc
    two := he.two hν hS hl ht hp hG hg hC
    bond_difference := hd g C hg hC hG
    spin_difference := he.spin_difference hν ht (by linarith only [hθ]) hD₀ hD
    positive := fun u v hu hv huv => Field.positive he hν hm hu hv huv
    current := hc
    overlap_bond := fun p w hp' hw hs hf =>
      Overlap.overlap_bond he hν hS hl ht hp hm hsh (hc 0 0) hp' hw hs hf
    overlap_first := fun u v w hw hf hu hv hs h₀ =>
      Overlap.overlap_first he hν hS hl ht hm hw hf hu hv hs h₀
    overlap_second := fun u v w hw hf hu hv hs h₀ =>
      Overlap.overlap_second he hν hS hl ht hm hw hf hu hv hs h₀
    ward := hw }⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
