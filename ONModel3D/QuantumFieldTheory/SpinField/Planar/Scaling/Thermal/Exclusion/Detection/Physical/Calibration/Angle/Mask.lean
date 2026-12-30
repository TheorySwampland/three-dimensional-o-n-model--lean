module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Mask

/-! An actual event on the wall has the same action as the
corresponding angular cylinder on the complex plane. -/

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

open Planar.Recovery.Plane.Sheet.Mirror.Block (mask compress compress_ae read_memLp)
open Equator.Plane.Bridge (observed_hit)
open Positive.Cross.Plane (agrees value)

theorem masked_compression {E : Set (SpinConfiguration 2)}
    (hm : MeasurableSet[observed 2 (Positive.Transfer.plane 0)] E)
    (he : ∀ σ, σ ∈ hit x ↔ reindex (turn 0) σ ∈ E) (V : Reading)
    {u : State} (hu : compress ν V = upright hν u) :
    compress ν (mask x V) = upright hν (Positive.Disk.Gibbs.restrict hm u) := by
  have hc : ⇑(compress ν (mask x V)).val =ᵐ[ν.toMeasure] (hit x).indicator (compress ν V).val :=
    (compress_ae ν (mask x V)).trans
      ((condExp_indicator ((read_memLp ν V).integrable one_le_two) (observed_hit x)).trans
        (compress_ae ν V).symm.indicator)
  have hr : ⇑(Positive.Cross.Plane.embed (Positive.Disk.Gibbs.restrict hm u)) =ᵐ[Wall.vacuum] E.indicator (Positive.Cross.Plane.embed u) :=
    (agrees _).trans ((restrict_ae hm u).trans (agrees u).symm.indicator)
  rw [hu] at hc
  apply Subtype.ext
  apply Lp.ext
  refine hc.trans ?_
  filter_upwards [upright_ae hν u,upright_ae hν (Positive.Disk.Gibbs.restrict hm u),
    (forward_preserving hν).quasiMeasurePreserving.ae hr] with σ h₁ h₂ h₃
  rw [h₂,h₃]
  by_cases hσ : σ ∈ hit x
  · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem ((he σ).mp hσ),h₁]
  rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem (mt (he σ).mpr hσ),Complex.ofReal_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
