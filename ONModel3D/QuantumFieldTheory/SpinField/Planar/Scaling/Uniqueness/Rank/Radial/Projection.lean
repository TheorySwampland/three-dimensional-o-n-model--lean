module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Slice

/-!
# Finite magnetic preparations for the symmetric energy sector

At a single law the closed low band, the band strictly below three,
and the exact cubic eigenspace all have tables made from physical
spin templates. No assumption that an invariant vector is primary
enters their construction. On the slice of equal ranks at two
cutoffs, one fixed low-band table works for all nearby laws.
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

include hν hS hp d hb ht

theorem bounded {D : Set ℝ} {L : ℝ} (hD : D ⊆ Iic L) :
    Nonempty (Preparation (step d x) (layer (step d x) (symmetric hν hS hp d x) D)
      (template d x) D) := by
  have f := family hν hS hp d hb ht
  exact prepare (f.heat x) (f.finite x L) (f.closed x) (f.invariant x) (f.mem x)
    (f.separates x) hD

theorem cubic :
    Nonempty (Preparation (step d x) (symmetric hν hS hp d x ⊓ level (step d x) 3)
      (template d x) {3}) := by
  rw [← singleton]
  exact bounded hν hS hp d hb ht x (L := 3) (singleton_subset_iff.mpr le_rfl)

theorem below :
    Nonempty (Preparation (step d x) (layer (step d x) (symmetric hν hS hp d x) (Iio 3))
      (template d x) (Iio 3)) :=
  bounded hν hS hp d hb ht x (L := 3) Iio_subset_Iic_self

theorem through (L : ℝ) :
    Nonempty (Preparation (step d x) (low (step d x) (symmetric hν hS hp d x) L)
      (template d x) (Iic L)) :=
  bounded hν hS hp d hb ht x (D := Iic L) (L := L) Subset.rfl

theorem stable {L M : ℝ} (h : L < M) :
    let C := symmetric hν hS hp d
    let W := fun y => low (step d y) (C y) L
    let _ : ∀ y, FiniteDimensional ℝ (W y) := (family hν hS hp d hb ht).low_dim L
    ∃ r ∈ Ioc L M, band (step d x) L = band (step d x) r ∧
      ∃ a : Preparation (step d x) (W x) (template d x) (Iic L),
        ∀ ε > (0:ℝ), ∃ t : Table (template d x) (W x) a.basis ε,
          ∀ᶠ y in 𝓝[slice (step d) C L r (finrank ℝ (W x))] x,
            Stable (W y) (template d y) t.row ε := by
  intro C W hd
  obtain ⟨r,hr,hr',he⟩ := gap hν hS hp d hb ht x h
  obtain ⟨a⟩ := through hν hS hp d hb ht x L
  refine ⟨r,⟨hr,hr'⟩,he,a,fun ε hε => ?_⟩
  obtain ⟨t⟩ := a.rows ε hε
  refine ⟨t,?_⟩
  have hl : low (step d x) (C x) L = low (step d x) (C x) r := congrArg (C x ⊓ ·) he
  have hs := (family hν hS hp d hb ht).stable_slice hr x hl a.basis t
  simpa only [Fintype.card_fin] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
