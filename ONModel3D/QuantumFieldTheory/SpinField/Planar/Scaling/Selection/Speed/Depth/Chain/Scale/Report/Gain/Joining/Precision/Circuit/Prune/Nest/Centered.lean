module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move

/-! Apply the array estimate to the exact centered observations that are used for the upper comparison of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical NonGaussian MeasureTheory Filter Finset
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {s : Radial.System Q Δ}
    {ι : Type} {a : ι → Ring} {S T : Finset ι} {i j : ι}
    {b : Ring} {f : Point 2 → Point 2} {k : Point 2 → ℝ}
    {X Y : ι → Field 2 → ℝ}
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

open Recovery.Strong.Magnetic (info)
open Letter.Packet.Field.Annulus (move region beyond move_info move_integral)
open Real (exp)

def Admitted (P : FieldLaw 2) (t D : ℝ) :=
  ∀ {ι : Type} {a : ι → Ring} {S : Finset ι} {X : ι → Field 2 → ℝ},
    Separated t a S → (∀ i ∈ S, Measurable[info (a i).zone] (X i)) →
    (∀ i ∈ S, ∀ ω, X i ω ∈ Set.Icc (0:ℝ) 1) →
    (∀ i ∈ S, (∫ ω, X i ω ∂P.toMeasure) ≤ exp (-t)) →
      (∫ ω, ∏ i ∈ S, X i ω ∂P.toMeasure) ≤ t^(-(D*(S.card:ℝ)))

theorem Admitted.centered {t : ℝ} (hp : Admitted μ t D) (s : Radial.System Q Δ)
    (hs : Separated t a S)
    (hx : ∀ i ∈ S, Measurable[info
      (region (⟨(a i).size,(a i).live⟩ : Spacing) ∩ beyond 0 ((a i).size/8))] (X i))
    (hu : ∀ i ∈ S, ∀ ω, X i ω ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i ∈ S, (∫ ω, X i ω ∂m₀) ≤ exp (-t)) :
    (∫ ω, ∏ i ∈ S, X i (Annulus.move (a i).pos ω) ∂m₀) ≤ t^(-(D*(S.card:ℝ))) := by
  refine hp (X := fun i => X i ∘ Annulus.move (a i).pos) hs ?_
    (fun i hi _ => hu i hi _) (fun i hi =>
      (move_integral s.normalized (a i).pos (X i)).trans_le (he i hi))
  intro i hi
  refine (hx i hi).comp (move_info _ ?_)
  intro y hy
  have hb := hy.2
  change (a i).size/8 ≤ Critical.Interaction.radius (y - (a i).pos - 0) at hb
  rw [sub_zero] at hb
  exact ⟨hb,hy.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
