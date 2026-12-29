module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Discard

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Finite

/-! The choice of a sign for every bin may depend on the mesh.
Only the individual bin indicators need a strong realization. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
  {W : ι → Reading}
  {r : ℕ} {a : ι → Spin → Fin r}

def Bin (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (a : ι → Spin → Fin r) : Prop :=
  (∀ i, Measurable (a i)) ∧ ∀ k, ∀ ε > (0:ℝ), ∃ G : Field 2 →ᵇ ℝ, ∀ᶠ i in l,
    loss vacuum (entry a k i) (fun σ => G (Window.normalized h (j i) σ)) < ε

theorem Bin.of_strong (ha : ∀ i, Measurable (a i))
    (hs : ∀ k, Strong h l j t D (entry a k)) : Bin h l j a := by
  refine ⟨ha,fun k ε hε => ?_⟩
  obtain ⟨G,hg⟩ := hs k _ hε
  exact ⟨G.test,hg.mono fun _ hi => hi.2⟩

theorem WeakZero.bin (hw : WeakZero h l j W) (hS : IsRawField S)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (ha : Bin h l j a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ w : Fin r → ℝ, (∀ k, |w k| ≤ 1) →
      |∫ σ, W i σ * w (a i σ) ∂vacuum| < ε := by
  have he (i k) : MeasurableSet {σ | a i σ = k} := ha.1 i (measurableSet_singleton k)
  have hi (k) : Tendsto (fun i => ∫ σ in {σ | a i σ = k}, W i σ ∂vacuum) l (𝓝 0) := by
    refine (hw.pair hS hm hb (fun i => (integrable_const (1:ℝ)).indicator (he i k))
      (ha.2 k)).congr fun i => ?_
    rw [← integral_indicator (he i k)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    by_cases hh : a i σ = k <;> simp [hh]
  have ht := tendsto_finsetSum Finset.univ fun k _ => (hi k).abs
  simp only [abs_zero,Finset.sum_const_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi w hw
  have hv : Integrable (W i) vacuum := .of_bound (hm i).aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb i σ))
  rw [← by_level (ha.1 i) (fun k => hv.mul_const (w k))]
  refine (Finset.abs_sum_le_sum_abs ..).trans_lt ((Finset.sum_le_sum fun k _ => ?_).trans_lt hi)
  rw [integral_mul_const,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
