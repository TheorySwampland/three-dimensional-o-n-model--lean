module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Occupation.Degree

/-! Each added-address branch is evaluated on the support with just that one extra site. A mixed difference of order greater than the remaining budget therefore vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {δ : ℝ}
    {U A : Finset Site} {D : Program F u r η θ B}
    {f : Table.Map (Fiber F u r V)}

open Scaling.Equator.Quiet.Level.Refined.Valuation (alternating alternating_insert alternating_congr)
variable {d n : ℕ} {P Q : Sheet F u r}

theorem slice_insert (i : Site) (S : Finset Site) :
    slice P X (insert i S) = within (subset_insert i X) (slice P (insert i X) S) := by
  rw [slice,slice,within_trans]
  exact within_congr _ _ _ (by ext j; simp)

theorem Degree.increment (h : Degree d P) (m : ℕ) (w : Fiber F u r X)
    (hx : Disjoint X A) (ha : d + 1 < A.card) {i : Site} (hi : i ∈ A) :
    alternating (fun S => increment D a m P w i (insert i S)) (A.erase i) = 0 := by
  have hz : Disjoint (insert i X) (A.erase i) := by
    refine disjoint_left.mpr fun j hj he => ?_
    rcases mem_insert.mp hj with rfl|hj
    · exact notMem_erase _ _ he
    exact disjoint_left.mp hx hj (mem_erase.mp he).2
  have hd : d < (A.erase i).card := by rw [card_erase_of_mem hi]; omega
  let v := act D a m (insert i X) (enlarge (subset_insert i X) w)
  let z := (act D a m X w).comp (within (subset_insert i X))
  refine (alternating_congr (g := fun S => (v-z) (slice P (insert i X) S)) ?_).trans
    (h.linear hz hd (v-z))
  intro S _
  have hh : slice P (insert i X) (insert i S) = slice P (insert i X) S :=
    within_congr _ _ _ (by ext j; simp)
  rw [Collar.increment,hh,slice_insert]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
