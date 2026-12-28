module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Radial.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Radial.Match

/-! Calibrate the metric from a genuine lattice visit. The matrix
limit uses the same finite templates for all entries. The finite
detector-word functionals are also realized by physical spin words
on the indicated energy space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial

open Filter Module Critical MeasureTheory Thermal
open Thermal.Crossing (Spectrum)
open NonGaussian (betaChi)
open Uniqueness.Rank.Radial (H template)
open Uniqueness.Rank.Radial.Projection (Row Preparation combine readingAt grid)
open Reference QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p)) {W : Submodule ℝ (H d x)} {D : Set ℝ}
    {A ι X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {B : Detector A X} {P : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}

include hν hS hp in
theorem calibration (T : Preparation (Uniqueness.Rank.Radial.step d x) W (template d x) D)
    (v : Basis ι ℝ W) (a : ℕ → Spacing) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val))
    (h : Experiment K b B P q) (hn : h.Normalized) :
    ∃ (r : ℕ → ι → Row) (f : ℕ → ℕ) (t : (↥B.sites → A) → Row)
      (G : X →L[ℝ] X →L[ℝ] ℝ),
      let Y := fun s i j => readingAt (grid ν S p (a (f s))) 0 (r s i) (r s j)
      Tendsto f atTop atTop ∧
      (∀ s i, ∀ z : W, ⟪combine (template d x) (r s i),z.val⟫_ℝ = ⟪v i,z⟫_ℝ) ∧
      h.Tested (fun i => (v i).val) (fun y => combine (template d x) (t y)) ∧
      (∀ u : X, u ≠ 0 → 0 < G u u) ∧
      (∀ i j, G (b j) (b i) = ⟪v i,v j⟫_ℝ) ∧
      (∀ i j, Tendsto (fun s => Y s i j) atTop (𝓝 (G (b j) (b i)))) ∧
      (Matches q P (force K b B P) h.zero Y →
        Balanced K q P (force K b B P) h.zero (fun i j => G (b j) (b i))) := by
  obtain ⟨r,hr,hr'⟩ := lattice hν hS hp d x T v
  obtain ⟨f,hf,hf'⟩ := hr' a ha hl
  let := T.finite
  obtain ⟨t₀⟩ := T.rows 1 one_pos
  choose t ht using fun y : ↥B.sites → A => functional t₀ v (fun j =>
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (P ⟨B.sites,y⟩)))
  have ht' : h.Tested (fun i => (v i).val) (fun y => combine (template d x) (t y)) :=
    (h.tested_iff _ _).mpr fun y j => (ht y j).symm
  obtain ⟨G,hG,hg⟩ := h.reflect _ _ hn ht'
  have hh (i j) : Tendsto (fun s => readingAt (grid ν S p (a (f s))) 0 (r s i) (r s j))
      atTop (𝓝 (G (b j) (b i))) := by
    rw [hg]
    simpa only [pow_zero,one_apply_eq_self] using hf' 0 i j
  refine ⟨r,f,t,G,hf,hr,ht',hG,hg,hh,fun hm => ?_⟩
  exact (hm.axial (B := fun i j => G (b j) (b i)) hh).balanced h.carries h.flat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial
