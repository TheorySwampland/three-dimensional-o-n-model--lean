module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Cylinder

/-! Transport of conditional means is equivalent to convergence of
orthogonal projections on the whole coupling, tested on moving inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory Transport
open UniqueCFT.Entropy.Kosaki (GermLimit projection_tendsto_of_dense)
open scoped Topology

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {D : ℕ → MeasurableSpace Ω} {J : Set.Iic (inferInstance : MeasurableSpace (Field 2))}

theorem Realization.germ_limit (r : Realization ρ ν μ π G F)
    (h : Transports ρ ν μ π G D J.val) :
    GermLimit (embed r.field) (record μ.toMeasure h.limit)
      (fun n => record ρ (pulled_le (r.mesh n) (h.le n))) := by
  intro u x hu
  exact projection_tendsto_of_dense (Transport.total μ)
    (fun _ hx => Transport.cylinder (J := J) r h hx) hu

theorem Realization.transports (r : Realization ρ ν μ π G F) (hd : ∀ n, D n ≤ m)
    (hl : GermLimit (embed r.field) (record μ.toMeasure J.property)
      (fun n => record ρ (pulled_le (r.mesh n) (hd n)))) :
    Transports ρ ν μ π G D J.val := by
  refine ⟨hd,J.property,?_⟩
  intro X Z hX hZ hx
  let u n := (hx.varying n).toLp _
  have hu n : ⇑(u n) =ᵐ[ρ] Z n ∘ π n := (hx.varying n).coeFn_toLp
  have ht := (Transport.tendsto_iff hu (embedded r.field hX.coeFn_toLp)).mpr hx
  exact (Transport.tendsto_iff
    (fun n => project_sample (r.mesh n) (hd n) (hu n) (hZ n))
    (project_field r.field J.property hX.coeFn_toLp)).mp (hl ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
