module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusMode
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The Fourier readings of a magnetic window can be used even on
nonsequential filters. Passing to a finite torus avoids any tightness
requirement on the real-valued lattice readings themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter MeasureTheory UnitAddTorus
open scoped Topology BoundedContinuousFunction NNReal

variable {ι : Type*} {k : ℕ} {l : Filter ι}

abbrev Torus (k : ℕ) := UnitAddTorus (Fin k)

def reduce (r : ℝ) (x : Fin k → ℝ) : Torus k := fun j => (x j / r : ℝ)

theorem continuous_reduce (r : ℝ) : Continuous (reduce (k := k) r) :=
  continuous_pi fun j => (AddCircle.continuous_mk' 1).comp ((show Continuous (fun x : Fin k → ℝ => x j) from continuous_apply j).div_const r)

def project (r : ℝ) (μ : FiniteMeasure (Fin k → ℝ)) : FiniteMeasure (Torus k) :=
  ⟨μ.toMeasure.map (reduce r), inferInstance⟩

def character (u x : Fin k → ℝ) : ℂ :=
  Complex.exp (((∑ j, u j * x j : ℝ) : ℂ) * Complex.I)

theorem mode_reduce (m : Fin k → ℤ) (r : ℝ) (x : Fin k → ℝ) :
    mFourier m (reduce r x) =
      character (fun j => 2 * Real.pi * (m j : ℝ) / r) x := by
  simp only [mFourier,ContinuousMap.coe_mk,reduce,fourier_coe_apply,character]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  ring

def WeakPhase (l : Filter ι) (P : ι → FiniteMeasure (Fin k → ℝ))
    (μ : FiniteMeasure (Fin k → ℝ)) : Prop :=
  ∀ u : Fin k → ℝ, Tendsto (fun i => ∫ x, character u x ∂(P i).toMeasure)
    l (𝓝 (∫ x, character u x ∂μ.toMeasure))

variable {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}

theorem WeakPhase.mass (h : WeakPhase l P μ) :
    Tendsto (fun i => (P i).toMeasure.real Set.univ) l (𝓝 (μ.toMeasure.real Set.univ)) := by
  have he (Q : FiniteMeasure (Fin k → ℝ)) :
      (∫ x, character 0 x ∂Q.toMeasure).re = Q.toMeasure.real Set.univ := by
    simp [character,integral_const]
  simp only [← he]
  exact (Complex.continuous_re.tendsto _).comp (h 0)

private theorem integral_mode (Q : FiniteMeasure (Fin k → ℝ)) (r : ℝ) (m : Fin k → ℤ) :
    (∫ x, mFourier m x ∂(project r Q).toMeasure) =
      ∫ x, character (fun j => 2 * Real.pi * (m j : ℝ) / r) x ∂Q.toMeasure := by
  change (∫ x, mFourier m x ∂Q.toMeasure.map (reduce r)) = _
  rw [integral_map (continuous_reduce r).measurable.aemeasurable
    (mFourier m).continuous.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall (mode_reduce m r))

theorem WeakPhase.torus (h : WeakPhase l P μ) (r : ℝ) :
    Tendsto (fun i => project r (P i)) l (𝓝 (project r μ)) := by
  let C : ℝ≥0 := μ.mass + 1
  have hb : ∀ᶠ i in l, (project r (P i)).mass ≤ C := by
    filter_upwards [h.mass.eventually (gt_mem_nhds
      (lt_add_one (μ.toMeasure.real Set.univ)))] with i hi
    apply NNReal.coe_le_coe.mp
    change ((P i).toMeasure.map (reduce r)).real Set.univ ≤ _
    rw [map_measureReal_apply (continuous_reduce r).measurable MeasurableSet.univ,
      Set.preimage_univ]
    exact hi.le
  have hc := isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Torus k) C
  refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  have H : Tendsto (fun i => project r (P i)) (U : Filter ι)
      (𝓟 {Q : FiniteMeasure (Torus k) | Q.mass ≤ C}) :=
    tendsto_principal.mpr (hb.filter_mono hU)
  obtain ⟨Q,_,hQ⟩ := hc.ultrafilter_le_nhds (U.map fun i => project r (P i)) H
  have hQ' : Tendsto (fun i => project r (P i)) (U : Filter ι) (𝓝 Q) := hQ
  suffices Q = project r μ by rw [← this]; exact hQ'
  apply FiniteMeasure.toMeasure_injective
  apply Critical.measure_eq_of_modes
  intro m
  let g : Torus k →ᵇ ℂ := .ofNormedAddCommGroup (mFourier m)
    (mFourier m).continuous 1 fun p => (Critical.norm_mode ..).le
  have h₁ := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hQ' g
  have h₂ : Tendsto (fun i => ∫ x, mFourier m x ∂(project r (P i)).toMeasure) l
      (𝓝 (∫ x, mFourier m x ∂(project r μ).toMeasure)) := by
    simp_rw [integral_mode]
    exact h _
  exact tendsto_nhds_unique h₁ (h₂.mono_left hU)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
