module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Reading

/-! Appending the empty selected sector to the unchanged letters leaves their actual priced graph unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)


open Acceleration.Support (point unit)
open Acceleration.Start (includeCell includeCell_point)
open Joining.Translation.Reversal.Origin (room extend_eq subword)
open Joining.Precision.Circuit.Board (RoomFor)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
set_option maxHeartbeats 1100000

theorem append_empty {Y : Finset Site} (h : RoomFor r (r/2) (r/2) u ∅ Y X)
    (y : Space F (r/2) r Y) :
    h.glue η (point η (unit F (r/2) r ∅)) y = includeCell F r h.right h.snd y := by
  refine N.ext fun f => ?_
  let L := (N.eval _).flip f
  let z := point η (unit F (r/2) r ∅)
  have ht : Tested L := ⟨f,fun _ => rfl⟩
  refine congrFun (Calibration.Parent.on_points η
    (Joining.Translation.Reversal.Origin.tested_right h η ht z)
    (show Tested (L.comp (includeCell F r h.right h.snd)) from Turn.tested_reindex _ _ ht) ?_) y
  intro w
  unfold z
  rw [Joining.Translation.Reversal.Origin.right_apply,h.point,ContinuousLinearMap.comp_apply,
    includeCell_point]
  refine congrArg L (congrArg (point η) (Subtype.ext ?_))
  exact empty_join _

def initialGraph : Space F u r X :=
  includeCell F r S.lower Subset.rfl (Seed.background S W (Seed.rest X) c)

omit [Fintype A] in
theorem assigned_zero (e : Fin 0 → V) :
    Seed.assigned S J W (empty_subset X) rfl c e = initialGraph S W c := by
  let y := Seed.splitEquiv A (empty_subset X) c
  have hi : (Seed.choice S J y.1).chosen ∅ 0 rfl e = point θ (unit F (r/2) r ∅) := by
    unfold Acceleration.Start.Source.chosen Acceleration.Start.Source.product
    exact empty_product _ S.protect S.small _
  change Seed.Append.extend θ S.pos S.lower (empty_subset X)
    (Seed.background S W (Seed.rest (X \ ∅)) y.2)
    (((Seed.choice S J y.1).chosen ∅ 0 rfl) e) = _
  rw [hi,extend_eq,append_empty]
  have he (Z : Finset Site) (hz : Z = X) (hZ : Z ⊆ X) :
      includeCell F r S.lower hZ (Seed.background S W (Seed.rest Z) (subword hZ c)) =
        initialGraph S W c := by subst Z; rfl
  exact he _ sdiff_empty sdiff_subset

omit [Fintype A] in
theorem source_head :
    labelledSource S v J U W t c 0 = Seed.stamp F u r X ∅ (initialGraph S W c) := by
  let z : ↥(X.powersetCard 0) := ⟨∅,mem_powersetCard.mpr ⟨empty_subset _,rfl⟩⟩
  rw [labelledSource,Seed.polynomial,_root_.sum_apply,sum_eq_single_of_mem z (mem_univ z)]
  · exact congrArg (Seed.stamp F u r X ∅)
      (assigned_zero (Seed.augment S) (Seed.augmented J U W t) W c (fun _ => (1,t⁻¹ • v)))
  intro w _ hn
  exact (hn (Subtype.ext (card_eq_zero.mp (mem_powersetCard.mp w.property).2))).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
