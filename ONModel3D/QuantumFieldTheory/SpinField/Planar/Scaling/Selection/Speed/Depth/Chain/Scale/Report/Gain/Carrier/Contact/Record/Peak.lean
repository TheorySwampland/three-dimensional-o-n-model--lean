module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Compare.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import Mathlib.Tactic.Linarith

/-! If the second heights on a geometric chain are unbounded, pick
records going to infinity. The earlier heights of every fixed order
are bounded by multiples of the same records. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory StatisticalMechanics NonGaussian Critical
open Chain (axis radius)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}

/-- The scale of a record and the moment bounds back to the start of
the chain. -/
structure Peak (ν : ProbabilityMeasure Ω) (b L : ℕ) (l : Ultrafilter ℕ)
    (j : ℕ → ℕ) (D M : ℕ → ℝ) : Prop where
  index : Tendsto j l atTop
  size : Tendsto D l atTop
  tall : ∀ᶠ i in (l : Filter ℕ), D i ≤ height ν 2 (radius b L (j i))
  bound : ∀ k, ∀ᶠ i in (l : Filter ℕ), ∀ u ≤ j i, height ν k (radius b L u) ≤ M k * D i

private theorem record_index (ν : ProbabilityMeasure Ω) (b L : ℕ)
    (h : ∀ C : ℝ, ∃ j, C < height ν 2 (radius b L j)) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ Tendsto (fun i => height ν 2 (radius b L (j i))) atTop atTop ∧
      ∀ i, 1 ≤ height ν 2 (radius b L (j i)) ∧
        ∀ u ≤ j i, height ν 2 (radius b L u) ≤ height ν 2 (radius b L (j i)) := by
  classical
  let f (u : ℕ) := height ν 2 (radius b L u)
  have hf (u : ℕ) : 0 ≤ f u := lpNorm_nonneg
  let T (i : ℕ) := 1 + i + ∑ u ∈ range i, f u
  let j i := Nat.find (h (T i))
  have hj (i : ℕ) : T i < f (j i) := Nat.find_spec (h _)
  have he (i : ℕ) : 1+(i:ℝ) ≤ f (j i) :=
    (le_add_of_nonneg_right (sum_nonneg (s := range i) fun u _ => hf u)).trans (hj i).le
  have hi (i : ℕ) : i ≤ j i := by
    by_contra! hi
    have h₁ : f (j i) ≤ ∑ u ∈ range i, f u :=
      single_le_sum (f := f) (fun u _ => hf u) (mem_range.mpr hi)
    have h₂ := hj i
    unfold T at h₂
    linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) i]
  refine ⟨j,tendsto_atTop_mono hi tendsto_id,tendsto_atTop_mono (fun i =>
    (le_add_of_nonneg_left zero_le_one).trans (he i)) tendsto_natCast_atTop_atTop,fun i => ?_⟩
  refine ⟨(le_add_of_nonneg_right (Nat.cast_nonneg i)).trans (he i),fun u hu => ?_⟩
  rcases hu.eq_or_lt with rfl | hu
  · exact le_rfl
  exact (not_lt.mp (Nat.find_min (h (T i)) hu)).trans (hj i).le

/-- Use one cluster law of the physical meshes at the records. -/
theorem exists_peak (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : Pinned.Sealed ν) {b : ℕ} (hb : 0 < b) (L : ℕ)
    (h : ∀ C : ℝ, ∃ j, C < height ν 2 (radius b L j)) :
    ∃ Q ∈ clusterLaws ν S p, ∃ (l : Ultrafilter ℕ) (j : ℕ → ℕ) (D M : ℕ → ℝ),
      Peak ν b L l j D M ∧ Tendsto j l (axis ν S p Q b L) := by
  obtain ⟨j,hj,hD,hmax⟩ := record_index ν b L h
  choose M _ hM using compare hν hs hb L
  let a (i : ℕ) := Meet.Restart.mesh (radius b L (j i))
  have ha : Vanishing a := Meet.Restart.mesh_limit.comp ((Chain.radius_top hb L).comp hj)
  obtain ⟨φ,Q,hφ,hQ,_⟩ := probe_extract hν hS hp ha
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto (j ∘ φ) l atTop := (hj.comp hφ.tendsto_atTop).mono_left hl
  refine ⟨Q,⟨_,ha.subseq hφ,hQ.1⟩,l,j ∘ φ,fun i => height ν 2 (radius b L (j (φ i))),M,
    ⟨hu,(hD.comp hφ.tendsto_atTop).mono_left hl,.of_forall fun i => le_rfl,fun k => ?_⟩,?_⟩
  · exact .of_forall fun i => hM k _ _ (hmax (φ i)).1 (hmax (φ i)).2
  · refine tendsto_inf.mpr ⟨hu,tendsto_comap_iff.mpr ?_⟩
    simp only [Function.comp_def,Chain.physical]
    exact hQ.1.mono_left hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
