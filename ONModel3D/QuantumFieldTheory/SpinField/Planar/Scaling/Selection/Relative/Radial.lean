module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Radial.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

/-! The ordinary pairing in the analytic drift argument is read
on a single sequence from the actual cluster law. The rows have
exact prescribed projections to the symmetric magnetic eigenspace
at energy three. Their finite lattice Gram measurements converge
to the positive metric before the marked tests are imposed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial

open Filter Module Critical MeasureTheory Thermal
open Thermal.Crossing (Spectrum)
open NonGaussian (betaChi)
open Uniqueness.Rank.Radial (H template symmetric)
open Uniqueness.Rank.Radial.Projection (Row combine readingAt grid)
open Selection.Threshold Reference QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))
    {A ι X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {B : Detector A X} {P : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}

noncomputable abbrev Cubic := symmetric hν hS hp d x ⊓ level (Uniqueness.Rank.Radial.step d x) 3

theorem cubic (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (v : Basis ι ℝ (Cubic hν hS hp d x)) (h : Experiment K b B P q) (hn : h.Normalized) :
    ∃ (a : ℕ → Spacing) (r : ℕ → ι → Row) (t : (↥B.sites → A) → Row)
      (G : X →L[ℝ] X →L[ℝ] ℝ),
      let Y := fun s i j => readingAt (grid ν S p (a s)) 0 (r s i) (r s j)
      Vanishing a ∧ Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val) ∧
      (∀ s i, ∀ z : Cubic hν hS hp d x,
        ⟪combine (template d x) (r s i),z.val⟫_ℝ = ⟪v i,z⟫_ℝ) ∧
      h.Tested (fun i => (v i).val) (fun y => combine (template d x) (t y)) ∧
      (∀ u : X, u ≠ 0 → 0 < G u u) ∧
      (∀ i j, G (b j) (b i) = ⟪v i,v j⟫_ℝ) ∧
      (∀ i j, Tendsto (fun s => Y s i j) atTop (𝓝 (G (b j) (b i)))) ∧
      (Matches q P (force K b B P) h.zero Y →
        Balanced K q P (force K b B P) h.zero (fun i j => G (b j) (b i))) := by
  obtain ⟨T⟩ := Uniqueness.Rank.Radial.Projection.cubic hν hS hp d hb ht x
  obtain ⟨a,ha,hl⟩ := x.property
  obtain ⟨r,f,t,G,hf,hr,hword,hG,he,hlim,haxis⟩ :=
    calibration hν hS hp d x T v a ha hl h hn
  unfold Vanishing at ha
  exact ⟨a ∘ f,r,t,G,ha.comp hf,hl.comp hf,hr,hword,hG,he,hlim,haxis⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial
