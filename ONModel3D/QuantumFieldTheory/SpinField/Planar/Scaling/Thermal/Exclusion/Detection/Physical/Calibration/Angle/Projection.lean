module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cut

/-! The conditional projection of the oriented half-space product
is the original Haar product state after the real coordinate change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open CenterPlane (observed)
open Planar.Recovery.Plane (face)
open Planar.Recovery.Plane.Sheet.Mirror.Block (Reading)
open Equator.Rigid.Special.Axis.Purity (turned_condExp)
open Selection.Network.Eliminate.Origin.Outside (turn)
open Positive.Cross.Plane (State)
open Positive.Disk.Gibbs (restrict restrict_ae)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

open Planar.Recovery.Plane.Sheet.Mirror.Block (compress compress_ae)
open Selection.Network.Eliminate.Origin.Outside (turn_upper)
open Positive.Disk (Exterior vector_before project0 attach attach_lift)
open Positive.Opposite (reverse)
open Positive.Rank (Patch)
open FixedCenter.Large.Projection (lift)
open Wall (Observable vacuum)
open Function

def display {X : Observable} (hx : DependsOn (reverse X) (Stiffness.Markov.lower 2 0)) :
    Reading := by
  refine ⟨fun σ => (X (oriented σ) : ℂ),?_,‖X‖,fun σ => ?_⟩
  · apply CenterPlane.measurable_observed
      ((Complex.measurable_ofReal.comp X.continuous.measurable).comp oriented_continuous.measurable)
    intro σ τ he
    simp only [Function.comp_apply,oriented_lower]
    exact congrArg Complex.ofReal (hx (x := reindex (turn 0) σ) (y := reindex (turn 0) τ)
      fun v hv => he _ ((turn_upper 0 v).mpr hv))
  rw [Complex.norm_real]
  exact X.norm_coe_le_norm _

theorem display_project {X : Observable}
    (hx : DependsOn (reverse X) (Stiffness.Markov.lower 2 0)) :
    compress ν (display hx) = upright hν (project0 X) := by
  let F := ⇑(reverse X) ∘ reindex (turn 0)
  have ht : Integrable (⇑(reverse X)) ν.toMeasure := by
    rw [Equator.Rigid.Special.Axis.Purity.law_eq hν]
    exact Wall.integrable _
  have hi : Integrable F ν.toMeasure :=
    (Selection.Network.Eliminate.Origin.Outside.turn_preserving hν 0).integrable_comp_of_integrable ht
  have hf : (display hx).val = Complex.ofRealCLM ∘ F := by
    funext σ
    change (X (oriented σ) : ℂ) = _
    rw [oriented_lower]
    rfl
  have hm : vacuum[⇑(reverse X) | observed 2 (Positive.Transfer.plane 0)] =ᵐ[vacuum]
      ⇑(Positive.Cross.Plane.embed (project0 X)) :=
    (Stiffness.Markov.given_mirror NonGaussian.Threshold.betaChi_pos Positive.Transfer.phase
      (Wall.integrable X)).trans ((Positive.Disk.projected X).symm.trans
        (Positive.Cross.Plane.agrees _).symm)
  have h : ν.toMeasure[F | face] =ᵐ[ν.toMeasure]
      ⇑(Positive.Cross.Plane.embed (project0 X)) ∘ reindex (turn 0) :=
    (turned_condExp hν ht).trans ((forward_preserving hν).quasiMeasurePreserving.ae_eq_comp hm)
  apply Subtype.ext
  apply Lp.ext
  refine (compress_ae ν (display hx)).trans ?_
  rw [hf]
  exact (Complex.ofRealCLM.comp_condExp_comm (m := face) hi).symm.trans
    ((h.fun_comp Complex.ofReal).trans (upright_ae hν _).symm)

def packet (U : Exterior h) (f : Positive.Test (Patch h)) :=
  display (vector_before U f)

theorem packet_attach (hh : 1 ≤ h) (U : Exterior h) (f : Positive.Test (Patch h)) :
    compress ν (packet U f) = upright hν (attach U (lift f)) := by
  rw [attach_lift hh]
  exact display_project hν _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
