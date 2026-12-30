module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabMesh

/-! One common probability space for the thermal rows and their continuum magnetic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open scoped Topology

open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Exterior (Cylinder)

/-- Couple all field tests to a common limit while the lattice law varies at every step. -/
structure Coupling {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (ρ : Measure Ξ) (ν : ℕ → Measure Ω) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Ω) (G : Ξ → Field 2) (F : ℕ → Ω → Field 2) : Prop where
  mesh : ∀ n, MeasurePreserving (π n) ρ (ν n)
  field : MeasurePreserving G ρ μ.toMeasure
  measurable : ∀ n, Measurable (F n)
  limit : ∀ f : SpinTest 2, TendstoInMeasure ρ
    (fun n ξ => F n (π n ξ) f) atTop (fun ξ => G ξ f)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}

abbrev Realization (ρ : Measure Ξ) (b : ℕ → Length.Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → SpinConfiguration 2) (G : Ξ → Field 2)
    (F : ℕ → SpinConfiguration 2 → Field 2) : Prop :=
  Coupling ρ (fun n => (XY.freeState (b n)).toMeasure) μ π G F

variable {Q : FieldLaw 2} {G : Ξ → Field 2} {S : LatticeFamily}
    {a z : ℕ → Spacing} {b : ℕ → Length.Band}

theorem Coupling.square {Ω : Type*} [MeasurableSpace Ω] [IsProbabilityMeasure ρ]
    {ν : ℕ → Measure Ω} {π : ℕ → Ξ → Ω} {F : ℕ → Ω → Field 2}
    {U : Set (Point 2)} {X : Field 2 → ℝ} (r : Coupling ρ ν Q π G F) (h : Cylinder U X) :
    Square ρ (fun n => X ∘ F n ∘ π n) (X ∘ G) :=
  ⟨h.memLp_comp ρ r.field.measurable,
    fun n => h.memLp_comp ρ ((r.measurable n).comp (r.mesh n).measurable),
    h.converges (fun n => (r.measurable n).comp (r.mesh n).measurable)
      r.field.measurable r.limit⟩

theorem slab_mesh_tendsto {π : ℕ → Ξ → SpinConfiguration 2}
    (r : Realization ρ b Q π G (fun n => Recovery.Strong.Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q) (f : SpinTest 2) :
    Tendsto (fun n => ∫ ξ, (Recovery.Strong.Mesh.field S (fun _ => z n) (a n) (π n ξ) f -
      G ξ f) ^ 2 ∂ρ) atTop (𝓝 0) := by
  let L (n : ℕ) := Recovery.Strong.Mesh.field S (fun _ => z n) (a n)
  let P (n : ℕ) := law (XY.freeState (b n)) S (fun _ => z n) (a n)
  let e (ω : Field 2) := ω f
  let square (ω : Field 2) := e ω ^ 2
  have hm : Measurable e := (continuous_eval_const f).measurable
  have hb : Measurable square := hm.pow_const 2
  have hP (n : ℕ) : MeasurePreserving (L n ∘ π n) ρ (P n).toMeasure := by
    have h : MeasurePreserving (L n) (XY.freeState (b n)).toMeasure (P n).toMeasure := ⟨(lattice_scaled hS (fun _ => z n) (a n)).1, rfl⟩
    exact h.comp (r.mesh n)
  have h₂ : Integrable square Q.toMeasure ∧ (∀ n, Integrable square (P n).toMeasure) ∧
      Tendsto (fun n => ∫ ω, square ω ∂(P n).toMeasure) atTop (𝓝 (∫ ω, square ω ∂Q.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_const, P, square, e] using
      h.field.2 2 (fun _ => f)
  have hchange {H : Ξ → Field 2} {μ : Measure (Field 2)} (hH : MeasurePreserving H ρ μ) :
      (∫ ξ, square (H ξ) ∂ρ) = ∫ ω, square ω ∂μ := by
    rw [← hH.map_eq, integral_map hH.measurable.aemeasurable hb.aestronglyMeasurable]
  refine Equator.Rigid.Special.Axis.Margin.integral_sq_sub_tendsto (u := fun n ξ => e (L n (π n ξ))) (v := fun ξ => e (G ξ))
    (fun n => ?_) ?_ (r.limit f) ?_
  · exact (memLp_two_iff_integrable_sq (hm.comp (hP n).measurable).aestronglyMeasurable).mpr
      ((hP n).integrable_comp_of_integrable (h₂.2.1 n))
  · exact (memLp_two_iff_integrable_sq (hm.comp r.field.measurable).aestronglyMeasurable).mpr
      (r.field.integrable_comp_of_integrable h₂.1)
  · change Tendsto (fun n => ∫ ξ, square ((L n ∘ π n) ξ) ∂ρ) atTop (𝓝 (∫ ξ, square (G ξ) ∂ρ))
    rw [hchange r.field]
    exact h₂.2.2.congr fun n => (hchange (hP n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
