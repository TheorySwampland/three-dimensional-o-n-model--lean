module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Opposite

/-! Realize the squared plane norm by two strict half-space
readings on the original critical Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)
open MeasureTheory StatisticalMechanics PhaseDiagram
open Wall (Observable vacuum)
open Positive.Cross (wave)
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Positive.Opposite (reverse)
open Positive.Transfer (plane)
open Stiffness.Markov (given lower integral_mirror_sq)
open CenterPlane (measurable_observed)

variable {p r : ℕ} {X : Observable}

def twin (p : ℕ) (X : Observable) : Observable :=
  reverse (recenter p X) * recenter p X

theorem twin_pos (p : ℕ) (hx : ∀ σ, 0 ≤ X σ) (σ) : 0 ≤ twin p X σ := mul_nonneg (hx _) (hx _)

theorem recenter_lower (hx : DependsOn X (box r : Set Site)) (hp : r ≤ p) :
    DependsOn (recenter p X) (Stiffness.Markov.lower 2 0) := by
  intro σ τ he
  refine hx fun x hu => he ((Positive.Transfer.move p).symm x) ?_
  have hu' := ((Pressure.box_mem_iff _ _).mp hu 2).2
  change (Positive.Transfer.move p).symm x 2 ≤ 0
  simp [Positive.Transfer.move]
  omega

theorem read_ae (p : ℕ) (X : Observable) :
    ⇑(embed (read p X)) =ᵐ[vacuum] given Positive.Transfer.law (plane 0) (recenter p X) :=
  (Positive.Cross.Plane.agrees _).trans (Positive.Disk.projected _)

theorem twin_mass (hx : DependsOn X (box r : Set Site)) (hp : r ≤ p) :
    (∫ σ, twin p X σ ∂vacuum) = ‖read p X‖^2 := by
  have hb := IsBoundedObservable.of_continuous (recenter p X).continuous
  have h := integral_mirror_sq NonGaussian.Threshold.betaChi_pos Positive.Transfer.phase
    (bounded_square hb) (measurable_observed hb.1 (recenter_lower hx hp)).stronglyMeasurable
  refine h.trans ?_
  rw [← embed.norm_map,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,← sq]
  exact integral_congr_ae ((read_ae p X).symm.mono fun _ he => congrArg (·^2) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
