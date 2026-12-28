module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Radial.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Reading

/-! A single choice of real lattice spacing at every refinement
recovers all pairs of insertion vectors and all fixed integer heat
moments. Every reading is a finite expression in the original spin
words, with the same unit and dilation calibration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial

open Filter Module
open scoped Topology InnerProductSpace

theorem diagonal {J : Type*} [Fintype J] {x : ℕ → ℕ → ℕ → J → ℝ}
    {y : ℕ → ℕ → J → ℝ} {z : ℕ → J → ℝ}
    (hx : ∀ s n i, Tendsto (fun k => x s k n i) atTop (𝓝 (y s n i)))
    (hy : ∀ n i, Tendsto (fun s => y s n i) atTop (𝓝 (z n i))) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n i, Tendsto (fun s => x s (f s) n i) atTop (𝓝 (z n i)) := by
  have hp (s) : ∃ k ≥ s, ∀ n ∈ Finset.range (s+1), ∀ i,
      ‖x s k n i - y s n i‖ ≤ tolerance s := by
    apply Eventually.exists (f := atTop)
    refine (eventually_ge_atTop s).and ((eventually_all_finset _).mpr fun n _ =>
      eventually_all.mpr fun i => ?_)
    exact (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (hx s n i))).eventually_le_const (tolerance_pos s)
  choose f hf hbound using hp
  refine ⟨f,tendsto_atTop_mono hf tendsto_id,fun n i => ?_⟩
  have he : Tendsto (fun s => x s (f s) n i - y s n i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tolerance_zero
    exact (eventually_ge_atTop n).mono fun s hs =>
      hbound s n (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) i
  simpa only [sub_add_cancel,zero_add] using he.add (hy n i)

open Critical MeasureTheory Thermal
open Thermal.Crossing (Spectrum)
open NonGaussian (betaChi)
open Uniqueness.Rank.Radial (H template)
open Uniqueness.Rank.Radial.Projection (Row Preparation combine readingAt grid synchronized)
open QFTInfra.Foundation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p)) {W : Submodule ℝ (H d x)} {D : Set ℝ}
    {ι : Type} [Fintype ι]

include hν hS hp in
theorem lattice (P : Preparation (Uniqueness.Rank.Radial.step d x) W (template d x) D)
    (v : ι → W) :
    ∃ r : ℕ → ι → Row,
      (∀ s i, ∀ z : W, ⟪combine (template d x) (r s i),z.val⟫_ℝ = ⟪v i,z⟫_ℝ) ∧
      ∀ a : ℕ → Spacing, Vanishing a →
      Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val) →
      ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ n i j,
        Tendsto (fun s => readingAt (grid ν S p (a (f s))) n (r s i) (r s j)) atTop
          (𝓝 ⟪(Uniqueness.Rank.Radial.step d x ^ n) (v i).val,(v j).val⟫_ℝ) := by
  obtain ⟨r,hr⟩ := representatives P
  refine ⟨fun s i => r s (v i),fun s i => (hr _).1 s,?_⟩
  intro a ha hl
  let u := fun s i => combine (template d x) (r s (v i))
  let y := fun s n (ij : ι × ι) => ⟪(Uniqueness.Rank.Radial.step d x ^ n) (u s ij.1),u s ij.2⟫_ℝ
  let z := fun n (ij : ι × ι) =>
    ⟪(Uniqueness.Rank.Radial.step d x ^ n) (v ij.1).val,(v ij.2).val⟫_ℝ
  let X := fun s k n (ij : ι × ι) =>
    readingAt (grid ν S p (a k)) n (r s (v ij.1)) (r s (v ij.2))
  have hx (s n) (ij : ι × ι) : Tendsto (fun k => X s k n ij) atTop (𝓝 (y s n ij)) :=
    synchronized hν hS hp d n _ _ x a ha hl
  have hy (n : ℕ) (ij : ι × ι) : Tendsto (fun s => y s n ij) atTop (𝓝 (z n ij)) :=
    (((Uniqueness.Rank.Radial.step d x ^ n).continuous.tendsto _).comp
      (hr (v ij.1)).2).inner (𝕜 := ℝ) (hr (v ij.2)).2
  obtain ⟨f,hf,ht⟩ := diagonal hx hy
  exact ⟨f,hf,fun n i j => ht n (i,j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial
