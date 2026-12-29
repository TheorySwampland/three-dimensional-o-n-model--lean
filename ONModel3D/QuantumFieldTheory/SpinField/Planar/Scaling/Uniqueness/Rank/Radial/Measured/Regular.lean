module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Open

/-! A dense open set of regular symmetric cubic levels. The thermal
test and the location of the lowest singlet do not enter the two
spectral cutoffs. -/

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

include hν hS hp d

theorem symmetric_regular :
    let m := Radial.count d (symmetric hν hS hp d)
    Dense {x | ∀ᶠ y in 𝓝 x, m y = m x} := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  let : ∀ x, FiniteDimensional ℝ (band (step d x) 4) := fun x => finite_band hν hS hp d x 4
  have f := family hν hS hp d
  exact detected f.heat f.moments (cyclic_symmetric hν hS hp d)
    (fun x v hv => f.separates x v hv.1)

theorem regular_both :
    Dense {x | Nonempty (Projection.Regular (step d) (symmetric hν hS hp d) 3 x)} := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  refine (family hν hS hp d).regular_both 3 ?_ (symmetric_regular hν hS hp d)
  intro x
  obtain ⟨M,hM,_,he⟩ := gap hν hS hp d x (show (3:ℝ) < 4 by norm_num)
  exact ⟨M,hM,he⟩

/-- Choose both cutoff pairs on a common nonempty open region,
with the multiplicities of the endpoint and both low bands fixed. -/
theorem region {U : Set ↥(clusterLaws ν S p)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ g : Projection.Regular (step d) (symmetric hν hS hp d) 3 x,
      ∃ V : Set ↥(clusterLaws ν S p), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, Radial.count d (symmetric hν hS hp d) y =
          Radial.count d (symmetric hν hS hp d) x ∧
          y ∈ Projection.slice (step d) (symmetric hν hS hp d) g.q g.r
            (Module.finrank ℝ (Projection.low (step d x) (symmetric hν hS hp d x) g.q)) ∧
          y ∈ Projection.slice (step d) (symmetric hν hS hp d) 3 g.M
            (Module.finrank ℝ (Projection.low (step d x) (symmetric hν hS hp d x) 3)) ∧
          ∃ k : Projection.Regular (step d) (symmetric hν hS hp d) 3 y,
            k.q = g.q ∧ k.r = g.r ∧ k.M = g.M := by
  obtain ⟨x,hx,⟨g⟩⟩ := (regular_both hν hS hp d).inter_open_nonempty U hu hne
  have hb : ∀ᶠ y in 𝓝 x, y ∈ U := hu.mem_nhds hx
  obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp
    (hb.and (g.endpoint.and (g.low_slice.and (g.high_slice.and g.nearby_same))))
  exact ⟨x,hx,g,V,ho,hm,fun _ hy => (hV hy).1,fun _ hy => (hV hy).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured
end
