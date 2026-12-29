module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Passage

/-! Continuation for a signed pair uses the actual angular test in
every position. Only its limiting correlation needs to be analytic.
There is no positivity requirement on the signed insertions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D A H : ι → Set Site} {W X : ι → Reading}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {x₀ x : E}

theorem zero_along {f : E → ι → ℝ} (hk : IsPreconnected K)
    (h₀ : K ∈ 𝓝 x₀) (hx : x ∈ K) (he : ∀ᶠ y in 𝓝 x₀, Tendsto (f y) l (𝓝 0))
    (ha : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
      ∃ a : E → ℝ, AnalyticOnNhd ℝ a K ∧ ∀ y ∈ K, Tendsto (f y) (U : Filter ι) (𝓝 (a y))) :
    Tendsto (f x) l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  obtain ⟨a,ha',ht⟩ := ha U hU
  have hz : a =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [he,h₀] with y hy hy'
    exact tendsto_nhds_unique (ht y hy') (hy.mono_left hU)
  have hh : a x = 0 :=
    ha'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hk (mem_of_mem_nhds h₀) hz hx
  exact hh ▸ ht x hx

theorem Screen.carry (hs : Screen h l j D H) (hS : IsRawField S)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (D i)) (hw : WeakZero h l j W)
    {Z : E → ι → Reading} (hk : IsPreconnected K) (h₀ : K ∈ 𝓝 x₀) (hx : x ∈ K)
    (hr : ∀ᶠ i in l, Resets (A i) (H i) ∧ D i ∩ A i ⊆ H i)
    (hu : ∀ᶠ y in 𝓝 x₀, ∃ C : ℝ, ∀ᶠ i in l,
      (Measurable (Z y i) ∧ Integrable (Z y i) vacuum ∧ DependsOn (Z y i) (A i)) ∧
      Integrable (fun σ => predictOld (H i) (Z y i) σ ^ 2) vacuum ∧
      (∫ σ, predictOld (H i) (Z y i) σ ^ 2 ∂vacuum) ≤ C)
    (ha : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
      ∃ a : E → ℝ, AnalyticOnNhd ℝ a K ∧ ∀ y ∈ K,
        Tendsto (fun i => ∫ σ, Z y i σ * W i σ ∂vacuum) (U : Filter ι) (𝓝 (a y))) :
    Tendsto (fun i => ∫ σ, Z x i σ * W i σ ∂vacuum) l (𝓝 0) := by
  refine zero_along (f := fun y i => ∫ σ, Z y i σ * W i σ ∂vacuum) hk h₀ hx ?_ ha
  filter_upwards [hu] with y hy
  obtain ⟨C,hC⟩ := hy
  exact hs.second hS hm hb hd hw hr (hC.mono fun _ hi => hi.1) (hC.mono fun _ hi => hi.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
