module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Footprint

/-! # Endpoint support of a report on the varying layer

The very same finite footprint works throughout the enlarged dose
interval, so no new support estimate is needed after conditioning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)

theorem channel_support_level (ω : Sample) (j : Label) (t : ℝ)
    (b : Option Posterior.Axis) (c : Fin 2) :
    DependsOn (W.channel ν r N.k (N.length j.1) ω.1 t (N.point ω j) b c)
      (N.footprint r ω j : Set Site) := by
  intro σ τ he
  unfold Grid.Window.channel Signal.field
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hw : W.weight ν N.k (N.length j.1) ω.1 t (N.point ω j) b x = 0
  · rw [hw,zero_mul,zero_mul]
  rw [he x (N.mem_footprint.mpr ⟨hx,W.weight_support N.hk (N.length_four _) hw⟩)]

theorem family_support (ω : Sample) (k : Label) (a : Bool) (S : Finset Label)
    (j : ↥S) (x : Profile) :
    let Y := N.family W ν r ω k a S
    (∀ c, DependsOn (Y.signal x (j,c)) (N.footprint r ω j : Set Site)) ∧
      (∀ b c, DependsOn (Y.velocity x j b c) (N.footprint r ω j : Set Site)) := by
  refine ⟨fun c => N.channel_support_level W ν r ω j (N.varying ω a x j) none c,?_⟩
  intro b c σ τ he
  exact congrArg (fun t : ℝ => N.factor k j b * t)
    (N.channel_support_level W ν r ω j (N.varying ω a x j) (some b) c he)

theorem family_velocity (ω : Sample) (k : Label) (a : Bool) (j : ↥(N.patch ω k))
    (x : Profile) (b : Posterior.Axis) (c : Fin 2) :
    (N.family W ν r ω k a (insert k (N.patch ω k))).velocity x
      (N.insertEquiv ω k (some j)) b c =
      (N.family W ν r ω k a (N.patch ω k)).velocity x j b c := rfl

/-- Every selected row uses the same endpoint throughout all its
component scores. The endpoint may strictly enlarge its footprint. -/
def SpinBudget (a : Bool) (ω : Sample) (k : Label) (d : ℝ) : Prop :=
  ∀ j : ↥(N.patch ω k), ∃ B : Finset Site, N.footprint r ω j ⊆ B ∧
    Budget N.k N.D (Height.Endpoint.cost ν r (N.insertEquiv ω k)
      (N.family W ν r ω k a (insert k (N.patch ω k))) (N.family W ν r ω k a (N.patch ω k)) B) d

theorem heightBudget_of_spin (a : Bool) (ω : Sample) (k : Label) {d : ℝ}
    (h : N.SpinBudget W ν r a ω k d) : N.HeightBudget W ν r a ω k d := by
  intro j b
  obtain ⟨B,hB,hc⟩ := h j
  refine Height.Endpoint.budget ν r (N.insertEquiv ω k) _ _ j (0,b)
    (N.family_signal W ν r ω k a j)
    (fun x c => N.family_velocity W ν r ω k a j x (0,b) c) ?_ ?_ hc
  · intro x c σ τ he
    exact (N.family_support W ν r ω k a _ j x).1 c fun i hi => he i (hB hi)
  · intro x c σ τ he
    exact (N.family_support W ν r ω k a _ j x).2 (0,b) c fun i hi => he i (hB hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
