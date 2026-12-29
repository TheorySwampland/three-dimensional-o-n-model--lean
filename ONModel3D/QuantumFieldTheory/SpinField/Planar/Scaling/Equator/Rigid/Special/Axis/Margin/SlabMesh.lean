module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabMeshSquare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! The realized magnetic mesh converges in mean square for each real test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}

theorem slab_mesh_tendsto
    (r : Recovery.Plane.Realization ρ ν.toMeasure Q π G
      (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q)) (F : RealTest) :
    Tendsto (fun n => ∫ ξ, (Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n) (π n ξ)
      (componentTest 0 F) - G ξ (componentTest 0 F)) ^ 2 ∂ρ) atTop (𝓝 0) := by
  let L (n : ℕ) := Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)
  let P (n : ℕ) := law ν S (probeUnit ν S p) (a n)
  let f : SpinTest 2 := componentTest 0 F
  let e (ω : Field 2) := ω f
  let b (ω : Field 2) := e ω ^ 2
  have hm : Measurable e := (continuous_eval_const f).measurable
  have hb : Measurable b := hm.pow_const 2
  have hP (n : ℕ) : MeasurePreserving (L n ∘ π n) ρ (P n).toMeasure := by
    have h : MeasurePreserving (L n) ν.toMeasure (P n).toMeasure := ⟨r.measurable n, rfl⟩
    exact h.comp (r.mesh n)
  have h₂ : Integrable b Q.toMeasure ∧ (∀ n, Integrable b (P n).toMeasure) ∧
      Tendsto (fun n => ∫ ω, b ω ∂(P n).toMeasure) atTop (𝓝 (∫ ω, b ω ∂Q.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_const, P, b, e] using
      (Selection.probe_limit_of_tendsto hν hS hp ha hl).2 2 (fun _ => f)
  have hchange {H : Ξ → Field 2} {μ : Measure (Field 2)} (hH : MeasurePreserving H ρ μ) :
      (∫ ξ, b (H ξ) ∂ρ) = ∫ ω, b ω ∂μ := by
    rw [← hH.map_eq, integral_map hH.measurable.aemeasurable hb.aestronglyMeasurable]
  refine integral_sq_sub_tendsto (u := fun n ξ => e (L n (π n ξ))) (v := fun ξ => e (G ξ))
    (fun n => ?_) ?_ (r.limit f) ?_
  · exact (memLp_two_iff_integrable_sq (hm.comp (hP n).measurable).aestronglyMeasurable).mpr
      ((hP n).integrable_comp_of_integrable (h₂.2.1 n))
  · exact (memLp_two_iff_integrable_sq (hm.comp r.field.measurable).aestronglyMeasurable).mpr
      (r.field.integrable_comp_of_integrable h₂.1)
  · change Tendsto (fun n => ∫ ξ, b ((L n ∘ π n) ξ) ∂ρ) atTop (𝓝 (∫ ξ, b (G ξ) ∂ρ))
    rw [hchange r.field]
    exact h₂.2.2.congr fun n => (hchange (hP n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
