module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Conditional
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.AlmostEverywhere
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Support

/-! Passing almost everywhere statements on the chart to stacks sampled
jointly with their Gaussian readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set Replica Transport
open Linear (replica)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℝ} {f : (ι → ℝ) → ℝ}
  {μ : Measure (ι → ℝ)} {b : ℝ}

theorem ae_stack (γ : κ → Bool) (σ : ℝ) {P : Stack κ ι → Prop}
    (h : ∀ᵐ x ∂stackPrior μ κ, P x) : ∀ᵐ ω ∂law μ γ σ, P ω.1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_fst.ae h)

variable [IsProbabilityMeasure μ]

theorem ae_box (hp : HasDensity (Icc 0 d) f μ) (γ : κ → Bool) (σ : ℝ) :
    ∀ᵐ ω ∂law μ γ σ, ω.1 ∈ Coordinate.box (fun p => d p.2) :=
  ae_stack γ σ (stack_density κ (ν := fun _ => μ) (f := fun _ => f) fun _ => hp).ae_interior

theorem ae_encode (hp : HasDensity (Icc 0 d) f μ) (hd : ∀ i, 0 < d i)
    (hb : 0 < b) (γ : κ → Bool) (σ : ℝ) {P : Stack κ ι → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ ω ∂law μ γ σ, P (Coordinate.encode b (fun p => d p.2) ω.1) := by
  have h1 := stack_density κ (ν := fun _ => μ) (f := fun _ => f) fun _ => hp
  have h2 := Coordinate.map_encode_absolutelyContinuous (d := fun p : Option κ × ι => d p.2)
    hb (fun p => hd p.2) h1.absolutelyContinuous h1.ae_interior
  exact ae_stack γ σ (ae_of_ae_map (Coordinate.measurable_encode _ _).aemeasurable (h2.ae_le h))

theorem ae_differentiable (hp : HasDensity (Icc 0 d) f μ) (hd : ∀ i, 0 < d i)
    (hb : 0 < b) (γ : κ → Bool) (σ : ℝ) {g : (ι → ℝ) → ι → ℝ}
    (hg : ∃ K, LipschitzWith K g) :
    ∀ᵐ ω ∂law μ γ σ, ∀ c, DifferentiableAt ℝ g (Coordinate.encode b d (replica ω.1 c)) := by
  obtain ⟨K, hK⟩ := hg
  exact ae_encode hp hd hb γ σ (Linear.ae_differentiableAt_replica (κ := Option κ) hK)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
