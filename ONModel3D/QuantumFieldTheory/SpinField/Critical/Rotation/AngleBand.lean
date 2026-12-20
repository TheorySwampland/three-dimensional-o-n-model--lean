module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngleProjection

/-! The bounded generator on each angular window uses the spectral
cutoff already available for the insertion. The interval graph relation
gives the strong differential equation on that window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Set MeasureTheory Filter Hilbert6.Spectral Hilbert6.Spectral.Unbounded NonzeroQFT
open scoped Topology InnerProductSpace

namespace AngleGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)

private theorem band_bdd (m : ℕ) :
    (band m).indicator (1 : ℝ → ℂ) ∈ BddMeasurable ℝ := by
  refine ⟨measurable_const.indicator (band_measurable m),1,fun x => ?_⟩
  by_cases h : x ∈ band m <;> simp [h]

private theorem multiplier_bdd (m : ℕ) :
    insertionCutoffMultiplier m ∈ BddMeasurable ℝ := by
  refine ⟨Complex.measurable_ofReal.indicator (band_measurable m),m,fun x => ?_⟩
  by_cases h : |x| ≤ (m:ℝ)
  · simp [insertionCutoffMultiplier,h,Real.norm_eq_abs]
  · simp [insertionCutoffMultiplier,h]

def bounded (m : ℕ) := insertionSpectralCutoff hA m

theorem bounded_self (m : ℕ) : IsSelfAdjoint (bounded hA m) :=
  insertionSpectralCutoff_isSelfAdjoint hA (Nat.cast_nonneg m)

theorem bounded_project (m : ℕ) (x : H) : bounded hA m (project hA m x) = bounded hA m x := by
  change (bounded hA m * project hA m) x = _
  have hm : insertionCutoffMultiplier m * (band m).indicator (1 : ℝ → ℂ) =
      insertionCutoffMultiplier m := by
    funext s
    by_cases hs : |s| ≤ (m:ℝ) <;> simp [band,insertionCutoffMultiplier,hs]
  unfold bounded insertionSpectralCutoff project
  rw [← ProjectionValuedMeasure.integral_indicator _ (band_measurable m),
    ← ProjectionValuedMeasure.integral_mul _ (multiplier_bdd m) (band_bdd m),hm]

theorem project_graph (m : ℕ) {x y : H} (hxy : (x,y) ∈ A.graph) :
    project hA m y = bounded hA m x := by
  let μ := Unbounded.spectralMeasure hA
  let χ := (band m).indicator (1 : ℝ → ℂ)
  let e (s : ℝ) : ℂ := s
  have he : χ * e = insertionCutoffMultiplier m := by
    funext s
    by_cases hs : |s| ≤ (m:ℝ) <;> simp [χ,e,band,insertionCutoffMultiplier,hs]
  rw [← pmapIntegral_spectralMeasure hA] at hxy
  obtain ⟨u,rfl,rfl⟩ := LinearPMap.mem_graph_iff _ |>.mp hxy
  obtain ⟨hdom,happ⟩ := integral_apply_pmapIntegral μ (band_bdd m) Complex.measurable_ofReal u
  have hop := (LinearPMap.ext_iff.mp (pmapIntegral_of_bddMeasurable μ
    (show χ * e ∈ BddMeasurable ℝ by rw [he]; exact multiplier_bdd m))).2
  rw [μ.integral_indicator (band_measurable m),@hop (u : H) hdom Submodule.mem_top] at happ
  change μ (band m) _ = μ.integral (χ * e) (u : H) at happ
  rw [he] at happ
  exact happ

variable {r : ℝ} {V : ℝ → H}

theorem band_deriv (hc : ContinuousOn V (Ioo (-r) r)) (h0 : 0 < r)
    (hg : ∀ a ∈ Ioo (-r) r, (∫ t in (0:ℝ)..a, V t,V a - V 0) ∈ A.graph)
    (m : ℕ) {a : ℝ} (ha : a ∈ Ioo (-r) r) :
    HasDerivAt (fun x => project hA m (V x)) (bounded hA m (project hA m (V a))) a := by
  have hi := (hc.mono (ordConnected_Ioo.uIcc_subset
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr h0,h0⟩) ha)).intervalIntegrable (μ := volume)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo a ha)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ha))
  rw [bounded_project]
  apply (((bounded hA m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hd
    |>.add_const (project hA m (V 0))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
  change project hA m (V b) = bounded hA m _ + _
  rw [← project_graph hA m (hg b hb),map_sub,sub_add_cancel]

end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
