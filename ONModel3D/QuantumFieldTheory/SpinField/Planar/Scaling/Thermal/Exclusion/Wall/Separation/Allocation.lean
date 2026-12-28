module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeightedScore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Panel

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Project an entire finite angular report into the magnetic record
at once. The projected weights are nonnegative and their sum is at
most one at every point of the record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {w : I → Annulus t} {E F : Set (I → ℝ)}
  {A B : ι → Set Spin} {X : ι → Reading} {U : Ultrafilter ι}
  {α : Type} [Fintype α] {Z : α → ι → Reading} {Y : α → (I → ℝ) → ℝ}

theorem WeakImage.total [l.NeBot] (hy : ∀ a, WeakImage h l j w (Z a) (Y a))
    (hx : ∀ a i, Valid (Z a i)) (hs : ∀ i σ, ∑ a, Z a i σ ≤ 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    ∀ᵐ x ∂record w Q, ∑ a, Y a x ≤ 1 := by
  have ht (a) (_ : a ∈ Finset.univ) := (hy a).int
  refine ae_le_of_forall_setIntegral_le (integrable_finsetSum _ ht) (integrable_const (1:ℝ))
    fun E he _ => ?_
  obtain ⟨A,_,ha,_,_⟩ := Lift.pair h hν hS hj he MeasurableSet.empty
    (Set.disjoint_empty _) w
  rw [integral_finsetSum _ fun a _ => (hy a).int.integrableOn,setIntegral_const,
    smul_eq_mul,mul_one]
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ
    (fun a _ => (hy a).2.2 E A ha)) ha.marginal (.of_forall fun i => ?_)
  have hi (a) (_ : a ∈ Finset.univ) := (hx a i).int (vacuum.restrict (A i))
  change (∑ a, ∫ σ in A i, Z a i σ ∂vacuum) ≤ vacuum.real (A i)
  rw [← integral_finsetSum _ hi]
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    integral_mono (integrable_finsetSum _ hi) (integrable_const (1:ℝ)) (hs i)

theorem allocate (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j (U : Filter ι) atTop) (w : I → Annulus t)
    (hx : ∀ a i, Valid (Z a i)) (hs : ∀ i σ, ∑ a, Z a i σ ≤ 1) :
    ∃ Y, Allocation Y ∧ ∀ a, WeakImage h (U : Filter ι) j w (Z a) (Y a) := by
  choose y hy using fun a => weak_image h hν hS hj w (hx a)
  let E := {x | ∑ a, y a x ≤ 1}
  have he : MeasurableSet E := measurableSet_le
    (Finset.measurable_fun_sum _ fun a _ => (hy a).1) measurable_const
  let Y := fun a => E.indicator (y a)
  have hm (a) : Measurable (Y a) := (hy a).1.indicator he
  have hb (a x) : Y a x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases ht : x ∈ E
    · simpa only [Y,Set.indicator_of_mem ht] using (hy a).2.1 x
    simp [Y,ht]
  refine ⟨Y,⟨hm,hb,fun x => ?_⟩,fun a => (hy a).change (hm a) (hb a) ?_⟩
  · by_cases ht : x ∈ E
    · simpa only [Y,Set.indicator_of_mem ht] using (show ∑ a, y a x ≤ 1 from ht)
    simp [Y,ht]
  exact (WeakImage.total hy hx hs hν hS hj).mono fun _ hx' =>
    Set.indicator_of_mem (show _ ∈ E from hx') _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
