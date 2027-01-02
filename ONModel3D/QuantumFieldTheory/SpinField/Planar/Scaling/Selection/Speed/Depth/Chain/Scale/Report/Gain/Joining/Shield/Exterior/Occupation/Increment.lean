module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Occupation.Parts

/-! On every old graph the generator is the old-domain generator plus one term for each newly available address. The terminal table can itself vary with the domain. -/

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

abbrev Sheet (F : Frame κ) (u r : ℝ) := ∀ V : Finset Site, Table.Map (Fiber F u r V)

def slice (P : Sheet F u r) (X S : Finset Site) :=
  within (show X ⊆ X ∪ S from subset_union_left) (P (X ∪ S))

def act (D : Program F u r η θ B) (a : Wide) (m : ℕ) (V : Finset Site)
    (w : Fiber F u r V) := N.eval _ ((plain (D V)).run a m w)

def increment (D : Program F u r η θ B) (a : Wide) (m : ℕ) (P : Sheet F u r)
    (w : Fiber F u r X) (i : Site) (S : Finset Site) :=
  act D a m (insert i X) (enlarge (subset_insert _ _) w) (slice P (insert i X) S) -
    act D a m X w (slice P X S)

theorem rebase {S : Finset Site} (i : Site) (hi : i ∈ S) (P : Sheet F u r) :
    slice P (insert i X) S =
      within (insert_subset (mem_union_right X hi) subset_union_left) (P (X ∪ S)) := by
  refine within_congr _ _ _ ?_
  ext x
  simp only [mem_union,mem_insert]
  by_cases h : x = i
  · simp [h,hi]
  simp [h]

theorem Screened.expand (hd : Screened D) (ha : η.val ≤ a.val)
    (m : ℕ) (P : Sheet F u r) (S : Finset Site) (hs : Disjoint X S)
    (hf : Stack.Symmetric a (P (X ∪ S))) (w : Fiber F u r X) :
    act D a m (X ∪ S) (enlarge subset_union_left w) (P (X ∪ S)) =
      act D a m X w (slice P X S) + ∑ i ∈ S, increment D a m P w i S := by
  have he : (X ∪ S) \ X = S := by
    refine Finset.ext fun i => ?_
    rw [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_right.mp hs h⟩⟩
  have hx : X ⊆ X ∪ S := subset_union_left
  have hh := hd hx ha m _ hf w
  rw [he] at hh
  rw [act,run_plain,parts S,map_add,map_sum,hh]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have hu : insert i X ⊆ X ∪ S := insert_subset (mem_union_right X hi) subset_union_left
  have he' : (X ∪ S) \ insert i X = S.erase i := by
    conv_rhs => rw [← he]
    refine Finset.ext fun j => ?_
    rw [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,Finset.mem_sdiff]
    tauto
  have h₁ := hd hu ha m _ hf (enlarge (subset_insert i X) w)
  rw [he'] at h₁
  rw [map_sub,hh,increment,rebase i hi]
  exact congrArg (· - _) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
