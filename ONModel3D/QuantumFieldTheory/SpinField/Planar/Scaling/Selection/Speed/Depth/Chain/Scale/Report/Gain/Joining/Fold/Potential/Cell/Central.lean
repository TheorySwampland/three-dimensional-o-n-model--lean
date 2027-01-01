module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection

/-! At degree zero the finite report is the coarse projection of the block posterior of a projected insertion. -/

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


namespace Cell

open Actual.Update.Power (Pair extract center)
open Actual.Jet (Panel curve point discount_power)
open Actual.Update.Ring (Step)
open Actual.Reverse (Row)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open Actual.Update.Field (increment_sum)
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ : ℝ}

set_option maxHeartbeats 850000

open Chain.Scale.Report.Gain.Carrier (advance_apply blockSum blockSum_apply full_localize
  canon canon_sum)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand expand_crop crop
  move_inside child_room)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zeroMean_sum)
open Recovery.Layer.Band.Tree (combine)
open Meet.Reading (Sample)


theorem fine (hh : Homogeneous q) (V : Hilbert q) (m N : ℕ) :
    (Hilbert.tests q).expand (box (combine N m)) (central m N (canon hq V)) =
      blockSum hh m ((Hilbert.sample q hq).localize (box N) V) := by
  let g := partialWord (canon hq V) N
  have he : central m N (canon hq V) =
      ∑ u : ↥(box m), g ∘ crop (move_inside u.property (child_room m N)) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,← Meet.Correction.expand_apply,map_sum,blockSum_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Meet.Correction.expand_apply,expand_crop hh]
  unfold g
  rw [partial_expand,canon_sum]

theorem coarse [Nonempty A] (hh : Homogeneous q) (hz : ∀ S x, 0 < entries z S x)
    (ht : K.push q = z) (V : Hilbert q) (N : ℕ) :
    (Hilbert.tests z).expand (box N) (mixed hc hq N 0 (canon hq V) (canon hq V)) =
      (Hilbert.sample z hz).localize (box N)
        (advance hh hq ht ((Hilbert.sample q hq).localize (box N) V)) := by
  rw [Sample.localize_apply,Sample.projection,advance_apply,← fine hq hh V m N]
  refine congrArg _ (funext fun y => ?_)
  rw [mixed,vary,Meet.Coefficient.backward_apply,Meet.Taylor.zero]
  exact Meet.Taylor.actual_report (Hilbert.sample q hq) ht (Meet.Terminal.support hc N) y _

theorem localized {X : ℕ → Hilbert q} {Y : Hilbert q}
    (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun n => (Hilbert.sample q hq).localize (box n) (X n)) atTop (𝓝 Y) := by
  let Q := Hilbert.sample q hq
  have hu : Tendsto (fun n => Q.localize (box n) (X n - Y)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_iff_dist_tendsto_zero.mp h))
    intro n
    rw [dist_eq_norm]
    exact Q.localize_norm (box n) _
  simpa only [map_sub,sub_add_cancel,zero_add,Q] using hu.add (full_localize hq Y)

theorem coarse_limit [Nonempty A] (hh : Homogeneous q) (hz : ∀ S x, 0 < entries z S x)
    (ht : K.push q = z) (V : Hilbert q) :
    Tendsto (fun n => (Hilbert.tests z).expand (box n)
      (mixed hc hq n 0 (canon hq V) (canon hq V))) atTop (𝓝 (advance hh hq ht V)) := by
  simp_rw [coarse hc hq hh hz ht]
  exact localized hz ((advance hh hq ht).continuous.continuousAt.tendsto.comp (full_localize hq V))

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
