module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk

/-! On a nonempty word the bulk mass and all pointwise insertions are paid by the spacious physical room. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open MeasureTheory
open Joint.Density (covered ChargedAt cover_form)

namespace Covariance

variable (H : Covariance M W)
include H

theorem bulk_form (hw : Room.Housed F T w q) (hn : w.1 ≠ 0) (k : Fin d) :
    M.bulk.form W ((w,q),k) =
      ∫ y, F.grain T.fine Prod.fst (F.bulkSet T) (((w,q),k),y) *
        M.density.form W (w,F.around T.fine w y,k) := by
  let C := F.diagram.pull (Prod.fst : Hulled → Flow.Family) measurable_fst
  let A := fun p : Hulled => expense F.ratio.val p.1.2
  have hA : Measurable A := (measurable_size _).comp measurable_fst
  have h := H.spacious.bulk H.fit H.placement hw
  have hg := (h.mass hn).fair (σ := Prod.fst) (Z := F.bulkSet T) (p := (w,q)) (f := A) k
  refine (Symbol.average_form (covered M.density T.fine Prod.fst measurable_fst C)
    (C.pull Prod.fst measurable_fst) rfl
    (F.measurable_grain T.fine measurable_fst (F.measurableSet_bulkSet T))
    (hA.comp measurable_fst) (fun p => size_pos _ p.1.1) F.bound_nonneg W hg).trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : ((w,q),y) ∈ F.bulkSet T
  · have hp : ChargedAt F T.fine Prod.fst C (w,q) y := h.price hn y hy
    exact congrArg (_ * ·) ((cover_form M.density M.density_weight T.fine Prod.fst
      measurable_fst C (w,q) y k W).trans (ite_eq_left hp))
  have hz : F.grain T.fine Prod.fst (F.bulkSet T) (((w,q),k),y) = 0 :=
    Set.indicator_of_notMem hy _
  rw [hz,zero_mul,zero_mul]

theorem bulk (R : Rigid) (hw : Room.Housed F T w q) (hv : Room.Housed F T v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)
    (hn : w.1 ≠ 0) (hm : v.1 ≠ 0) (k : Fin d) :
    M.bulk.form W ((w,q),k) = polarity R.turn.2 w * M.bulk.form W ((v,R.sphere q),k) := by
  rw [H.bulk_form hw hn,H.bulk_form hv hm]
  refine R.measured _ _ _ fun y => ?_
  have hz := bulk_move R F T he q
  have hg := grain R (σ := Prod.fst) (σ' := Prod.fst)
    (a := (w,q)) (b := (v,R.sphere q)) he hz F T.fine k y
  by_cases hy : ((w,q),y) ∈ F.bulkSet T
  · rw [hg,H.density R hw.proper hv.proper he y (H.ample.margins.avoids hy) k]
    exact mul_left_comm _ _ _
  simp only [Frame.grain,Set.indicator_of_notMem hy,
    Set.indicator_of_notMem (mt (hz y).mpr hy),zero_mul,mul_zero]

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
