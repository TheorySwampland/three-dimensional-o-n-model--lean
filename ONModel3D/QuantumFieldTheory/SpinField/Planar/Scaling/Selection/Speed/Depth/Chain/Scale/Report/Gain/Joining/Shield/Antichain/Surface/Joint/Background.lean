module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Marginal
import Mathlib.Tactic.Linarith

/-! Subtract the initial marker cost only once. The bound is for the actual compensated gap in the spherical price and does not repeat the cost of the stopped antichain. -/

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


open Seed.Cap.Occupied.History.Cloud (Growth)
open Acceleration.Start.Global.Background (extra)
variable {M : ℝ}

theorem cost_growth (hg : Growth a b M) (hD : D ≤ 1) :
    b.cost D ≤ a.cost D + M := by
  have h₀ : b.cost D ≤ (b.add a).cost D :=
    b.dominate _ (fun i => (b.member i).first _) _
  have h₁ : (a.add a).cost D ≤ a.cost D := by
    refine Cloud.dominate _ _ ?_ _
    rintro (i|i) <;> exact a.member i
  exact h₀.trans ((hg.bound a D hD).trans (add_le_add_left h₁ _))

theorem Attached.compensated (ha : Attached b S h t V p L)
    (hL : 0 ≤ L) (hD : (1+L)*D ≤ 1) (hD' : D ≤ 1)
    (hp : Parts z g h S) (hg : Growth a b M) :
    extra g.point g.initialScale a.point a.height D ≤
      (∑ i ∈ S, (h i).gap (t i)) + (M + (∑ i ∈ S, ((V i).card:ℝ))*shell L) := by
  have h₀ : ((actual g).add a).cost D ≤ (b.add (actual g)).cost D := by
    refine Cloud.dominate _ _ ?_ _
    rintro (i|i)
    · exact ((actual g).member i).second _
    exact (hg.kept i).first _
  change ((actual g).add a).cost D - a.cost D ≤ _
  linarith only [h₀,ha.combined hL hD hp,cost_growth hg hD']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
