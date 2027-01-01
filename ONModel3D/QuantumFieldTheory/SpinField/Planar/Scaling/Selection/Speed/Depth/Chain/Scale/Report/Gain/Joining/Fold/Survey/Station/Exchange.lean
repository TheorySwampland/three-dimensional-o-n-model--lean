module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Outcome
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Group

/-! Apply the actual route prediction to a prescribed pair of private observations. All hypotheses refer to one grouped law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Reference Critical Finset Real Filter
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Letter (Word)
open Radial.Magnetic.Word.Cluster (Cell)
open Radial.Magnetic.Word.Track (Screened Room RealStep Sides report)
open Radial.Magnetic.Word.Probe (size)
open Radial.Magnetic.Word.Collar (base base_pow)
open Carrier.Tier (Route)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {B j M b m n h : ℕ} {c D : ℝ}

open Radial.Magnetic.Word.Random (Kernel)
open Radial.Magnetic.Word.Latent (outcome outcome_nonneg triple)
open Radial.Magnetic.Word.Ring (swap)
open Meet.Reading (project)
open scoped Topology

variable {A I J : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype I] [Fintype J] {K : Channel (width m) A} {q : Letters A}
    {r : Route A (Word A m)} {a : Cell} {S : Finset Site}

set_option maxHeartbeats 900000 in
theorem mixing (hc : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hD : 0 ≤ D) (hq : Trace.Strict q) (hshield : Trace.Shielded r q c D)
    (hn : 16 ≤ n) (hd : 2*(r.length*n) ≤ h) (hroom : Room B j a h S)
    (hs : K.support (a.rim h) ⊆ S)
    (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J)
    (hfg : Sides m a h F G) :
    WordJet.Shield.mix univ (outcome q (triple (Radial.Magnetic.Word.Track.report hs) (F.along Prod.fst) G))
      Prod.fst Radial.Magnetic.Word.Ring.swap (4*charge r.length (box (2*size B j)) c D n) := by
  have hp := Trace.cells_pack q m
  have he : exp (B*(j:ℝ)) ≤ (size B j:ℝ) := Nat.le_ceil _
  have ha : a.cost h ≤ size B j := Nat.cast_le.mp (hroom.2.1.trans he)
  have hw := stays ha (hroom.2.2.1.trans he)
  have hv := inset (by omega : r.length*n ≤ h) a
  obtain ⟨R,hR,hA⟩ := route r (hp.strict hq) hD hn (hshield _ hp) (rim a _)
    (outer ha hd) (hv.trans hw) sdiff_subset disjoint_sdiff_self_right
  rw [hr] at hA
  have ht := covered hroom.2.2.2 m
  obtain ⟨hi,ho⟩ := local_pair ht hroom.2.2.2 hfg
  exact recorded_mix hA (visible hw fun x y hxy => hR x y fun i hi => hxy i (hv hi))
    hi ho (outcome_nonneg q _) (observed hc hp (hp.strict hq) ht hw hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
