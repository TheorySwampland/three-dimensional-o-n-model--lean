module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Offset

/-! Add all native slots while keeping the same fixed set of markers. Overlap of their enlarged covering balls can only lower the resulting total spherical gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Spherical.Mixed (Graph)
open Seed.Cap.Occupied.History (Cloud)
open scoped Classical
variable {ι : Type} {S : Finset ι} {g : Graph} {h : ι → Graph} {z : Space}
    {a b : Cloud} {D L : ℝ}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History.Cloud (actual shell)
variable {t : ι → ℝ} {V : ι → Finset Site} {p : ι → Site → Space}


theorem Attached.gather (ha : Attached a S h t V p L) (hL : 0 ≤ L) (hD : (1+L)*D ≤ 1) :
    ∃ b : Cloud, (∀ i, b.Contains (a.point i) (a.height i)) ∧
      (∀ k ∈ S, ∀ i, b.Contains ((h k).point i) ((h k).initialScale i)) ∧
      b.cost D ≤ a.cost D + ∑ i ∈ S, ((h i).gap (t i) + (V i).card * shell L) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨a,a.member,fun x hx => (notMem_empty x hx).elim,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨b,hb,hh,hb'⟩ := ih (ha.restrict (subset_insert ..))
    refine ⟨b.add (actual (h i)),fun j => (hb j).first _,?_,?_⟩
    · intro k hk j
      rcases mem_insert.mp hk with rfl|hk
      · exact ((actual (h k)).member j).second _
      exact (hh k hk j).first _
    refine (ha.single hL hD hb i (mem_insert_self ..)).trans ?_
    rw [sum_insert hi,add_comm ((h i).gap _ + _),← add_assoc (a.cost D)]
    exact add_le_add_left hb' _

theorem Attached.combined (ha : Attached a S h t V p L) (hL : 0 ≤ L) (hD : (1+L)*D ≤ 1)
    (hp : Parts z g h S) :
    (a.add (actual g)).cost D ≤ a.cost D + (∑ i ∈ S, (h i).gap (t i)) +
      (∑ i ∈ S, ((V i).card:ℝ))*shell L := by
  obtain ⟨b,hb,hh,hb'⟩ := ha.gather hL hD
  refine (hp.cover D hb hh).trans ?_
  rwa [sum_add_distrib,← sum_mul,← add_assoc] at hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
