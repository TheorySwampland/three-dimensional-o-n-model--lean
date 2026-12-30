module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Extension

/-! Each genuine matrix unit acts on a product vector by rotating
the indicated spins and restricting to the corresponding cylinder. -/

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

open Equator.Plane.Bridge (in_area hit_iff)
open Equator.Plane (word measurable_digit)
open Planar.Recovery.Plane.Sheet.Mirror.Block (mask compress)
open Positive.Disk (Exterior attach)
open Positive.Disk.Gibbs (observed_cell)
open Positive.Rank (Patch)
open FixedCenter.Large.Projection (lift)

def address (hs : Within h s) (i : s) : Patch h :=
  ⟨exchange (place i.val.1),hs _ (in_area i)⟩

def cell (hs : Within h s) (x : Row s) : Set (Positive.Config (Patch h)) :=
  {w | ∀ i : s, Equator.Plane.digit i.val.2 (w (address hs i)) = x i}

theorem cell_measurable (hs : Within h s) (x : Row s) : MeasurableSet (cell hs x) := by
  unfold cell
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((measurable_digit _).comp (measurable_pi_apply _)) measurable_const

theorem mem_cell (hs : Within h s) (x : Row s) (σ : SpinConfiguration 2) :
    σ ∈ hit x ↔ reindex (turn 0) σ ∈ coord h ⁻¹' cell hs x := by
  rw [hit_iff]
  refine forall_congr' fun i => ?_
  have hi : turn 0 (address hs i).val = place i.val.1 := by
    funext k
    fin_cases k <;> simp [address,exchange,axis,Equiv.swap_apply_def,place,
      Selection.Network.Eliminate.Origin.Outside.turn_apply]
  change Equator.Plane.digit _ (σ _) = _ ↔
    Equator.Plane.digit _ (σ (turn 0 (address hs i).val)) = _
  rw [hi]

theorem packet_change (hh : 1 ≤ h) (hs : Within h s) (B : Gate x y)
    (U : Exterior h) (f : Positive.Test (Patch h)) :
    Planar.Recovery.Plane.Sheet.Mirror.Block.push B (packet U f) =
      mask x (packet U (f.comp (slide h B))) := by
  apply Subtype.ext
  funext σ
  change (hit x).indicator (fun w => (B.factor (reindex (mirror 0 0) w) : ℂ)) σ *
    (Positive.Disk.vector U f (oriented (B.change σ)) : ℂ) =
    (hit x).indicator (fun w => (Positive.Disk.vector U (f.comp (slide h B)) (oriented w) : ℂ)) σ
  by_cases hσ : σ ∈ hit x
  · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem hσ,← Complex.ofReal_mul,product_change hh hs]
  rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem hσ,zero_mul]

theorem digit_attach (hh : 1 ≤ h) (hs : Within h s) (B : Gate x y)
    (U : Exterior h) (f : Positive.Test (Patch h)) :
    Equator.Loop.Time.Light.Edge.digit hν s (Matrix.single x y 1)
      (upright hν (attach U (lift f))) =
    upright hν (Positive.Disk.Gibbs.restrict (observed_cell (cell_measurable hs x))
      (attach U (lift (f.comp (slide h B))))) := by
  rw [← packet_attach hν hh]
  refine (Planar.Recovery.Plane.Sheet.Mirror.Block.push_project B hν
    (Equator.Loop.Time.Light.Edge.digit_strong hν s (Matrix.single x y 1)) _).trans ?_
  rw [packet_change hh hs]
  exact masked_compression hν _ (mem_cell hs x) _ (packet_attach hν hh _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
