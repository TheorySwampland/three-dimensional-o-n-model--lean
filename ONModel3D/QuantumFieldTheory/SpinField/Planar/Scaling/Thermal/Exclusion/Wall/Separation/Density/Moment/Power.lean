module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Settled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Moment

/-! In finite dimension all powers of each linear projection suffice.
Only the limiting projection needs exponential integrability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

def form (u x : Fin k → ℝ) := ∑ j, u j * x j

theorem measurable_form (u : Fin k → ℝ) : Measurable (form u) := by
  unfold form
  fun_prop

theorem form_single (j : Fin k) : form (Pi.single j 1) = (fun x => x j) := by
  funext x
  simp [form,Pi.single_apply]

structure Moments (l : Filter ι) (P : ι → FiniteMeasure (Fin k → ℝ))
    (μ : FiniteMeasure (Fin k → ℝ)) : Prop where
  finite : ∀ i u (n : ℕ), Integrable (fun x => form u x ^ n) (P i).toMeasure
  exp : ∀ u (t : ℝ), Integrable (fun x => Real.exp |t * form u x|) μ.toMeasure
  limit : ∀ u (n : ℕ), Tendsto (fun i => ∫ x, form u x ^ n ∂(P i).toMeasure)
    l (𝓝 (∫ x, form u x ^ n ∂μ.toMeasure))

theorem Moments.phase (h : Moments l P μ) : WeakPhase l P μ := by
  intro u
  exact Taylor.characteristic (ν := fun i => (P i).toMeasure) (Z := fun _ => form u)
    (measurable_form u) (h.exp u) (fun _ => measurable_form u)
    (fun i => h.finite i u) (h.limit u)

theorem Moments.tight (h : Moments l P μ) : BoundedTail l P := by
  apply bounded_of_seconds
  · intro i j
    simpa only [form_single] using h.finite i (Pi.single j 1) 2
  intro j
  refine ⟨∫ x, x j ^ 2 ∂μ.toMeasure,?_⟩
  simpa only [form_single] using h.limit (Pi.single j 1) 2

theorem Moments.event (h : Moments l P μ) (hm : MeasurableSet E)
    (he : Settled μ.toMeasure E) :
    Tendsto (fun i => (P i).toMeasure.real E) l (𝓝 (μ.toMeasure.real E)) :=
  he.tendsto hm h.phase h.tight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
