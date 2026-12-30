module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reduction

/-! The actual wall projection onto a partition cell agrees with
the row reduction of its multiplier on the sample layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place word)
open Equator.Plane.Bridge (in_area Row hit)
open Stiffness.Markov (reindex)
open Selection.Network.Eliminate.Origin.Outside (turn)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (coord Patch)
open Positive.Disk.Split (Mask separate)
open Positive.Disk.Gibbs (Bin)
open Positive.Cross.Plane (State embed)
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy (readPattern)
open Angle (Within exchange)
open scoped Classical

variable {h : ℕ} {S : Mask h} {I : Type}

open Equator.Plane.Bridge (Config)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {i : ℕ}

include hW

theorem reduction_event {u : ℕ → Reading} {b : Bin S I} {j : I}
    (he : ∀ σ, (u i).value σ = if reindex (turn 0) σ ∈ b.event j then 1 else 0) :
    reduction hν W (Reading.multiplier u) i = b.operator j := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [reduction,realPlane_apply]
  refine Eq.trans (congrArg (row hν) (row_read hν hW (u := u) (i := i)
    (v := upright hν x) (w := upright hν (b.operator j x)) ?_)) (row_upright hν (b.operator j x))
  have hm : ⇑(embed (b.operator j x)) =ᵐ[Wall.vacuum] (b.event j).indicator (embed x) :=
    Positive.Disk.Cone.part_ae (b.event_measurable j) (embed x)
  filter_upwards [upright_ae hν x,upright_ae hν (b.operator j x),
    (forward_preserving hν).quasiMeasurePreserving.ae hm] with σ hx hy hz
  rw [hy,hz,hx,he]
  by_cases hs : reindex (turn 0) σ ∈ b.event j <;> simp [hs]

theorem bin_action [DecidableEq I] (S : Mask h) {u : I → ℕ → Reading}
    (hp : Vacuum.Partition (fun j => u j i)) (hw : ∀ j, Within h (u j i).s) :
    ∃ b : Bin S I, ∀ j, reduction hν W (Reading.multiplier (u j)) i = b.operator j := by
  obtain ⟨b,hb⟩ := bin S hp hw
  exact ⟨b,fun j => reduction_event hν hW (hb j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate
end
