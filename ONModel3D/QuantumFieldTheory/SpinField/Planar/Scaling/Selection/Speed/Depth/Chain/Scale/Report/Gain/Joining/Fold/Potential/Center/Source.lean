module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Source

/-! Homogeneous extraction and the reverse residual commute with moving centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Center

open Chain.Scale.Report.Gain.Carrier (canon energy)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord)
open Actual.Update (posterior)
open Actual.Update.Dual (reading)
open Actual.Update.Power (Pair update extract)
open Actual.Reverse (Test Row)
open Actual.Jet (point)
open Recovery.Layer.Band.Tree (combine)

variable {A : Type} {m s n k d : ℕ} {κ : ℝ} {H V W : Layers A}

set_option maxHeartbeats 700000


variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    {V W : Actual.Jet.Field q} {j : ℕ}

theorem direction_equal {v w : ℕ → Pair A s}
    (hv : ∀ i, Offset (v i).1 (w i).1) (hw : ∀ i, (v i).2 = (w i).2)
    (H : Pair A s) (n j d : ℕ) (t : ℝ) :
    direction hc (positive (hq j) hκ) (positive (hq (j+1)) hκ) s (d+1) (H,signal v n t) =
      direction hc (positive (hq j) hκ) (positive (hq (j+1)) hκ) s (d+1) (H,signal w n t) := by
  have ha : Offset (signal v n t).1 (signal w n t).1 := by
    simp only [signal,Prod.fst_sum,Prod.smul_fst]
    exact Offset.total fun i : Fin n => (hv i.val).scaled _
  have hb : (signal v n t).2 = (signal w n t).2 := by
    simp only [signal,Prod.snd_sum,Prod.smul_snd,hw]
  have he := ha.directed hc (positive (hq j) hκ) (positive (hq (j+1)) hκ) H (signal v n t).2 d
  conv_lhs at he => rw [Prod.mk.eta]
  conv_rhs at he => rw [hb,Prod.mk.eta]
  exact he

theorem source_equal (hv : ∀ i, Offset (layers hκ hq V i j) (layers hκ hq W i j))
    (Y : Actual.Jet.Field q) (F T : Actual.Jet.Law A s) (n : ℕ) :
    source hc hκ hq Y F V T n j = source hc hκ hq Y F W T n j := by
  refine sum_congr rfl fun d _ => ?_
  refine congrArg (extract ((n+1)^2) n) (funext fun t => ?_)
  exact direction_equal hc hκ hq (v := point hκ hq V T j) (w := point hκ hq W T j)
    hv (fun _ => rfl) _ n j d t

theorem defect_equal {V W : ℕ → Layers A} (ht : K.push (q j) = q (j+1))
    (hv : Offset (V j) (W j)) (F : ℕ → Row A s) :
    Interior.defect hc hκ hq F V j = Interior.defect hc hκ hq F W j := by
  have hc' : Interior.charge hc hκ hq s V j = Interior.charge hc hκ hq s W j := by
    rw [← Update.response_charge hc hκ hq s j ht,← Update.response_charge hc hκ hq s j ht]
    exact hv.read hc (positive (hq j) hκ) 1 (Update.average (positive (hq (j+1)) hκ) s)
  rw [Interior.defect,Interior.defect,hc']

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
