module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band

/-!
# An open dense set with finite magnetic covers

A single finite list, chosen at a prescribed tolerance, works at all
nearby laws. The closed low band includes every lower energy and the
cubic sector. For the latter the same choice also makes the heat
residual small.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (x : ↥(clusterLaws ν S p))

def Covered : Prop :=
  CoversLevel (step d) (symmetric hν hS hp d) (template d) 3 x ∧
    ∀ ε > (0:ℝ), ∃ s : Finset (Spin.Test →₀ ℝ), ∀ᶠ y in 𝓝 x,
      Approximates (low (step d y) (symmetric hν hS hp d y) 3) (template d y) s ε

include hb ht in
theorem covered {M : ℝ} {k : ℕ} (hr : 3 < M)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ slice (step d) (symmetric hν hS hp d) 3 M k) :
    Covered hν hS hp d x := by
  have f := family hν hS hp d hb ht
  exact ⟨f.cover_level (by norm_num) hr hs,fun _ he => f.cover_local hr hs he⟩

include hb ht in
theorem dense_cover :
    Dense (interior {x | Covered hν hS hp d x}) := by
  refine (regular_band hν hS hp d hb ht).mono fun x hx => ?_
  obtain ⟨M,hM,hs⟩ := hx
  have h := hs.mono (fun _ h => h.2)
  exact mem_interior_iff_mem_nhds.mpr
    (h.eventually_nhds.mono fun y hy => covered hν hS hp d hb ht y hM hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
