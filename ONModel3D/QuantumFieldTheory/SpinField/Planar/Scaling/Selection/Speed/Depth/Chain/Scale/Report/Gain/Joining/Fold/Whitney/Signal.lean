module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Entries
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Edge

/-! Recover the complete signed signal of a projected test before composing it with the varying detector direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Filter Finset Asymptotics Reference
open Meet (PositiveScale window depth)
open Meet.Reading (positive)
open Actual.Reverse (lift)
open Actual.Window (evaluate)
open Actual.Overlap (readout)
open Actual.Update (average)
open Actual.Residual (unitScale)
open Chain.Scale.Report (layers)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ} {D : Detector A X}
    {Z : ℕ → Letters A} {hκ : 0 < κ} {hz : ∀ s, Lower (Z s) κ}
    {G : ℕ → Actual.Row (Actual.Test.tests A) X}
    {s t k n N r B : ℕ} {x : X}

open Actual (measured_rows)
open Actual.Test (tests Dual)
open Meet (jet)
open Meet.Detection (signal signal_jet)
open Meet.Reading (Tests project)
open Meet.Trajectory (layer)
open Meet.Posterior (Base first)
open Meet.Resolvent (Sequence)
open Meet.Green (observe_jet)
open Selection.Path.Series (Family)
open Actual.Window (direction)
open PowerSeries WordJet

variable {S : Finset Site} {b : Base ℕ X (Dual A)}
    {R : Family ℕ X (Sequence (X × Dual A))} {i : ℤ}

def total (U : ℤ → Reference.Expansion ℕ A X) (k s : ℕ) (i : ℤ)
    (f : (↥S → A) → ℝ) (x : X) :=
  ∑ a ∈ range (k+1), PowerSeries.coeff a (Profile.test U s i f x)

omit [MeasurableSpace A] [BorelSpace A] in
theorem total_signal (b : Base ℕ X (Dual A)) (R : Family ℕ X (Sequence (X × Dual A)))
    (k s : ℕ) (i : ℤ) (f : (↥S → A) → ℝ) (x : X) :
    total ((tests A).cylinders.words b R) k s i f x =
      (b.law s i + (jet R k (fun _ => x) s i).2) ((tests A).expand S f) := by
  rw [total,test_sum,Tests.expand,map_sum]
  refine sum_congr rfl fun z _ => ?_
  have ht : ((tests A).cylinders.words b R i S z s).partialSum (k+1) x =
      (tests A).cylinders.entry S z (jet (signal b R i) k (fun _ => x) s) :=
    observe_jet (fun _ => (tests A).cylinders.entry S z) (signal b R i) k (fun _ => x) s
  rw [ht,signal_jet,Tests.entry,map_smul,smul_eq_mul]

omit [MeasurableSpace A] [BorelSpace A] in
theorem total_box (b : Base ℕ X (Dual A)) (R : Family ℕ X (Sequence (X × Dual A)))
    (k s : ℕ) (i : ℤ) (hS : S ⊆ box N) (f : (↥S → A) → ℝ) (x : X) :
    total ((tests A).cylinders.words b R) k s i f x =
      total ((tests A).cylinders.words b R) k s i (f ∘ project hS) x := by
  rw [total_signal,total_signal,Tests.expand_refine _ hS]

def argument {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (s : ℕ) (i : ℤ) :=
  direction R (fun _ => i) s

omit [MeasurableSpace A] [BorelSpace A] in
theorem total_row (b : Base ℕ X (Dual A)) (R : Family ℕ X (Sequence (X × Dual A)))
    (G : ℕ → Actual.Row (tests A) X) (k s : ℕ) (i : ℤ)
    (f : Actual.Reverse.Test A N) (x : X)
    (he : Kernel.functional (layer (R s)) i = (G (move i s)).terms.comp (argument R s i)) :
    total ((tests A).cylinders.words b R) k s i f x =
      evaluate N f (b.law s i) +
      (((evaluate N f).compFormalMultilinearSeries (G (move i s)).terms).comp
        (argument R s i)).partialSum (k+1) x := by
  rw [total_signal,← Actual.Window.functional_jet R (fun _ => i) k (fun _ => x) s]
  change evaluate N f (_ + (Kernel.functional (layer (R s)) i).partialSum (k+1) x) = _
  rw [he,map_add]
  simp only [FormalMultilinearSeries.partialSum,Meet.Green.observe_comp,map_sum,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
