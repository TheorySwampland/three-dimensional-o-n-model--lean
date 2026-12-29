module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Coordinate

/-! Use a common finite list of spin words to coordinatize the exact
symmetric cubic eigenspaces near a regular law. The same list gives
an invertible Gram matrix on all sufficiently fine realizing meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured

open Critical MeasureTheory Filter Set
open NonGaussian (betaChi)
open Thermal
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Projection (Preparation Table Stable columns)

include hν hS hp d

theorem cubic :
    Nonempty (Preparation (step d x) (symmetric hν hS hp d x ⊓ level (step d x) 3)
      (template d x) {3}) := by
  have f := family hν hS hp d
  rw [← Projection.singleton]
  exact Projection.prepare (f.heat x) (f.finite x 3) (f.closed x) (f.invariant x)
    (f.mem x) (f.separates x) (singleton_subset_iff.mpr le_rfl)

theorem coordinates (g : Projection.Regular (step d) (symmetric hν hS hp d) 3 x) :
    let W := fun y => symmetric hν hS hp d y ⊓ level (step d y) 3
    let _ : ∀ y, FiniteDimensional ℝ (W y) := (family hν hS hp d).endpoint_dim 3
    ∃ b : Preparation (step d x) (W x) (template d x) {3},
      ∀ ε > (0:ℝ), ∃ t : Table (template d x) (W x) b.basis ε,
        ∃ c > (0:ℝ), ∀ᶠ y in 𝓝 x, Stable (W y) (template d y) t.row ε ∧
          (∀ z, ‖z‖ ≤ 2 * ‖Fintype.linearCombination ℝ
            (columns (W y) (template d y) t.row) z‖) ∧
          ∀ a : ℕ → Spacing, Vanishing a →
            Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 y.val) →
            ∀ᶠ k in atTop, Accurate (lattice ν S p t.row (a k)) c ε := by
  intro W hd
  obtain ⟨b⟩ := cubic hν hS hp d x
  refine ⟨b,fun ε hε => ?_⟩
  obtain ⟨t⟩ := b.rows ε hε
  obtain ⟨c,hc,ha⟩ := calibration hν hS hp d x t
  have f := family hν hS hp d
  exact ⟨t,c,hc,(g.stable f t).and ((g.coefficients f t).and ha)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured
end
