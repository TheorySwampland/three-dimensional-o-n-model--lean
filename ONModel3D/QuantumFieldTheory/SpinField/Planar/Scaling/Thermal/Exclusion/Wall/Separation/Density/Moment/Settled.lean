module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Tight

/-! A finite decision is usable whenever its value is locally
constant almost everywhere under the limiting measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

def Settled (μ : Measure (Fin k → ℝ)) (E : Set (Fin k → ℝ)) : Prop :=
  ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, y ∈ E ↔ x ∈ E

theorem Settled.compl (h : Settled μ.toMeasure E) : Settled μ.toMeasure Eᶜ := by
  filter_upwards [h] with x hx
  exact hx.mono fun _ he => not_congr he

theorem Settled.boundary (h : Settled μ.toMeasure E) :
    μ.toMeasure.real (closure E) = μ.toMeasure.real E := by
  apply measureReal_congr
  filter_upwards [h] with x hx
  refine ⟨fun h' => ?_,fun h' => subset_closure h'⟩
  by_contra he
  have hh : Eᶜ ∈ 𝓝 x := hx.mono fun _ ha => mt ha.mp he
  obtain ⟨y,hy,he'⟩ := mem_closure_iff_nhds.mp h' Eᶜ hh
  exact hy he'

theorem Settled.upper (h : Settled μ.toMeasure E) (hf : WeakPhase l P μ)
    (ht : BoundedTail l P) (he : 0 < ε) :
    ∀ᶠ i in l, (P i).toMeasure.real E < μ.toMeasure.real E + ε := by
  rw [← h.boundary]
  filter_upwards [closed_comparison hf ht (isClosed_closure (s := E)) he] with i hi
  exact (measureReal_mono subset_closure).trans_lt hi

theorem Settled.tendsto (h : Settled μ.toMeasure E) (hm : MeasurableSet E)
    (hf : WeakPhase l P μ) (ht : BoundedTail l P) :
    Tendsto (fun i => (P i).toMeasure.real E) l (𝓝 (μ.toMeasure.real E)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.upper hf ht he,h.compl.upper hf ht (half_pos he),
    hf.mass.eventually (lt_mem_nhds (sub_lt_self _ (half_pos he)))] with i hi hj hk
  rw [Real.dist_eq,abs_lt]
  rw [measureReal_compl hm,measureReal_compl hm] at hj
  constructor <;> linarith only [hi,hj,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
