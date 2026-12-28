module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Atlas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Weighted

/-! Weighted observations of the entire field have limits on
the compact record. The weight may be any moving angular test,
with no support or continuity requirement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}

theorem whole_limit (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (F : Field 2 →ᵇ ℝ) :
    Tendsto (fun i => ∫ σ, F (Window.normalized h (j i) σ) ∂vacuum) l
      (𝓝 (∫ ω, F ω ∂Q.toMeasure)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.limit.1.comp hj) F
  refine ht.congr fun i => ?_
  change (∫ ω, F ω ∂(law ν S (probeUnit ν S p) (Window.mesh h (j i))).toMeasure) = _
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable
    F.continuous.aestronglyMeasurable]
  exact congrArg (fun R : ProbabilityMeasure (SpinConfiguration 2) =>
    ∫ σ, F (Window.normalized h (j i) σ) ∂R.toMeasure)
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)

def measuredLaw (h : Realizes ν S p u Q) (n : ℕ) {X : Reading} (hx : Valid X) :
    FiniteMeasure Atlas :=
  ⟨(loaded vacuum X).map (chart ∘ Window.normalized h n),by
    have : IsFiniteMeasure (loaded vacuum X) := loaded_finite hx
    infer_instance⟩

theorem measured_integral (h : Realizes ν S p u Q) (hS : IsRawField S)
    (n : ℕ) {X : Reading} (hx : Valid X) (G : Atlas →ᵇ ℝ) :
    (∫ x, G x ∂(measuredLaw h n hx).toMeasure) =
      ∫ σ, X σ * G (chart (Window.normalized h n σ)) ∂vacuum := by
  have hm : Measurable (Window.normalized h n) := (lattice_scaled hS (probeUnit ν S p) _).1
  change (∫ x, G x ∂(loaded vacuum X).map (chart ∘ Window.normalized h n)) = _
  rw [integral_map (chart_continuous.measurable.comp hm).aemeasurable
    G.continuous.aestronglyMeasurable,loaded_integral _ hx]
  rfl

theorem measured_mass (h : Realizes ν S p u Q) (hS : IsRawField S)
    (n : ℕ) {X : Reading} (hx : Valid X) : (measuredLaw h n hx).mass ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  change (measuredLaw h n hx).toMeasure.real Set.univ ≤ _
  have he := measured_integral h hS n hx 1
  change (∫ _, (1:ℝ) ∂(measuredLaw h n hx).toMeasure) = ∫ σ, X σ * 1 ∂vacuum at he
  simp only [mul_one,integral_const,smul_eq_mul] at he
  rw [he,NNReal.coe_one]
  simpa using integral_mono (hx.int vacuum) (integrable_const (1:ℝ)) fun σ => (hx.2 σ).2

theorem measured_limit (h : Realizes ν S p u Q) (hS : IsRawField S)
    (U : Ultrafilter ι) (j : ι → ℕ) (hx : ∀ i, Valid (X i)) :
    ∃ M : FiniteMeasure Atlas, ∀ G : Atlas →ᵇ ℝ, Tendsto
      (fun i => ∫ σ, X i σ * G (chart (Window.normalized h (j i) σ)) ∂vacuum)
      (U : Filter ι) (𝓝 (∫ x, G x ∂M.toMeasure)) := by
  let V := fun i => measuredLaw h (j i) (hx i)
  have hc := isCompact_setOfPred_finiteMeasure_le_of_compactSpace Atlas 1
  have ht : Tendsto V (U : Filter ι) (𝓟 {M | M.mass ≤ 1}) :=
    tendsto_principal.mpr (.of_forall fun i => measured_mass h hS _ _)
  obtain ⟨M,_,hm⟩ := hc.ultrafilter_le_nhds (U.map V) ht
  have he : Tendsto V (U : Filter ι) (𝓝 M) := hm
  exact ⟨M,fun G => (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp he G).congr
    fun i => measured_integral h hS _ _ G⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
