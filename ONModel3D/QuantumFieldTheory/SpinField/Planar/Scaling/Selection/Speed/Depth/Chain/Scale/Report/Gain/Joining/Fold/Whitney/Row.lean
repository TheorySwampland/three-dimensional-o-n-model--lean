module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Axis.Row

/-! A local polynomial is the true law plus the positive homogeneous rows. The detector and every cylinder act on this same element of the dual. -/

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

def localRow (hκ : 0 < κ) (hz : ∀ s, Lower (Z s) κ)
    (G : ℕ → Actual.Row (Actual.Test.tests A) X) (t k : ℕ) (x : X) :=
  (Actual.Test.sample (Z t) (positive (hz t) hκ)).law + (G t).terms.partialSum (k+1) x

def gapAt (D : Detector A X) (Z : ℕ → Letters A) (t u : ℕ) :=
  D.read (Z u) - D.read (Z t)

def radius (w : ℕ → ℝ) (s : ℕ) := unitScale w s^16

def Local (l : Filter ℕ) (w : ℕ → ℝ) (hκ : 0 < κ) (hz : ∀ s, Lower (Z s) κ)
    (D : Detector A X) (G : ℕ → Actual.Row (Actual.Test.tests A) X) : Prop :=
  ∀ B r N : ℕ, ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ,
    (i.natAbs:ℝ) ≤ B*window w s → ∀ x, ‖x‖ ≤ radius w s →
    ∀ m ≤ depth w B s ^ r, ∀ f : Actual.Reverse.Test A m, (∀ u, |f u| ≤ 1) →
      let t := move i s
      let t' := move i (s+1)
      |evaluate m f (localRow hκ hz G t k (gapAt D Z t t'+x)) -
        evaluate m f (localRow hκ hz G t' k x)| ≤ w s^N

theorem local_detector (D : Detector A X) :
    (Actual.Test.tests A).cylinders.operator D (localRow hκ hz G t k x) =
      D.read (Z t) + ((G t).forward D).partialSum (k+1) x := by
  rw [localRow,map_add]
  have hh : (Actual.Test.tests A).cylinders.operator D
      (Actual.Test.sample (Z t) (positive (hz t) hκ)).law = D.read (Z t) := by
    rw [Meet.Detection.Cylinders.operator_apply,Meet.Reading.Sample.entries_eq]
    rfl
  rw [hh]
  simp only [Actual.Row.forward,FormalMultilinearSeries.partialSum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',map_sum]

theorem local_test (f : Actual.Reverse.Test A N) :
    evaluate N f (localRow hκ hz G t k x) =
      average (positive (hz t) hκ) N f + readout k (evaluate N f) (G t).terms x := by
  rw [localRow,map_add,Actual.Update.Clip.average_sample]
  congr 1
  rw [FormalMultilinearSeries.partialSum,sum_range_succ',Actual.Row.zero,
    _root_.zero_apply,add_zero,map_sum]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
