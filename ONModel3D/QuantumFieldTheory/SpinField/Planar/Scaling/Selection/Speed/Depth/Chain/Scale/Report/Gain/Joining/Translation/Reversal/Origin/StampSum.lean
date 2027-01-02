module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Stamp

/-! Reindex the initial polynomial by precisely the subsets contained in the cut. The untracked passive letters stay fixed during this finite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Translation.Reversal.Passive (Accord Legal dual)
open Precision.Seed (stamp Mark)

variable {T : Finset Site} {k : ℕ} {h : RoomFor r u v u X Y T}
set_option maxHeartbeats 900000

def enlarge (h : X ⊆ T) (Z : ↥(X.powersetCard k)) : ↥(T.powersetCard k) :=
  ⟨Z.val,mem_powersetCard.mpr ⟨(mem_powersetCard.mp Z.property).1.trans h,
    (mem_powersetCard.mp Z.property).2⟩⟩

theorem stamp_sum (p : ↥(X.powersetCard k) → Space F u r X)
    (q : ↥(T.powersetCard k) → Space F u r T) (b : Space F v r Y)
    (he : ∀ Z, Same η (q (enlarge h.fst Z)) (h.glue η (p Z) b)) :
    Accord h η (∑ Z, Precision.Seed.stamp F u r X Z.val (p Z)) b (∑ Z, Precision.Seed.stamp F u r T Z.val (q Z)) := by
  intro f hf
  rw [map_sum,_root_.sum_apply,map_sum,_root_.sum_apply,map_sum,_root_.sum_apply]
  have hi : Function.Injective (enlarge (k := k) h.fst) :=
    fun _ _ e => Subtype.ext (congrArg (fun z : ↥(T.powersetCard k) => z.val) e)
  symm
  refine Fintype.sum_of_injective (enlarge h.fst) hi _ _ ?_ ?_
  · intro Z hz
    have ha : ¬Z.val ⊆ X := fun hZ => hz
      ⟨⟨Z.val,mem_powersetCard.mpr ⟨hZ,(mem_powersetCard.mp Z.property).2⟩⟩,Subtype.ext rfl⟩
    exact stamp_outside ha (q Z) f hf
  exact fun Z => (stamp_pair Z.val (he Z) f hf).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
