module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Subset

/-! Join two active assignments after separating the prescribed activation set. Both sides have the identical initial letter at every site, including the inactive ones. -/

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

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

variable (S : Start.Source F u r η E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (W : Site → A → Space F (r/2) r {0}) (d : E)

theorem assignment_join (h : RoomFor r u u u X Y (X ∪ Y)) (hd : Disjoint X Y)
    (c : ↥(X ∪ Y) → A) {i : ℕ} (hi : i ≤ k)
    (a : ↥(X.powersetCard i)) (b : ↥(Y.powersetCard (k-i))) :
    Same η
      (assigned S J W (mem_powersetCard.mp (join_mem hd hi a b)).1
        (mem_powersetCard.mp (join_mem hd hi a b)).2 c (fun _ => d))
      (h.glue η
        (assigned S J W (mem_powersetCard.mp a.property).1 (mem_powersetCard.mp a.property).2
          (subword h.fst c) (fun _ => d))
        (assigned S J W (mem_powersetCard.mp b.property).1 (mem_powersetCard.mp b.property).2
          (subword h.snd c) (fun _ => d))) := by
  let p : Site → Space F (r/2) r {0} := fun j =>
    if hj : j ∈ X ∪ Y then
      if j ∈ a.val ∪ b.val then J j (c ⟨j,hj⟩) d else W j (c ⟨j,hj⟩)
    else 0
  refine Arranged.same (p := p) (Arranged.assigned S J W d c _ _ ?_)
    (Arranged.glue (Arranged.assigned S J W d (subword h.fst c) _ _ ?_)
      (Arranged.assigned S J W d (subword h.snd c) _ _ ?_) hd rfl h)
  · intro j
    dsimp only [p]
    rw [dite_eq_left j.property]
  · intro j
    have hj : j.val ∉ b.val := fun hh =>
      disjoint_left.mp hd j.property ((mem_powersetCard.mp b.property).1 hh)
    dsimp only [p]
    rw [dite_eq_left (h.fst j.property)]
    simp only [mem_union,hj,or_false,subword]
  intro j
  have hj : j.val ∉ a.val := fun hh =>
    disjoint_left.mp hd ((mem_powersetCard.mp a.property).1 hh) j.property
  dsimp only [p]
  rw [dite_eq_left (h.snd j.property)]
  simp only [mem_union,hj,false_or,subword]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
