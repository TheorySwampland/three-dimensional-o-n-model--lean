module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Buffer
import Mathlib.Tactic.Linarith

/-! Enlarge the contact relation to a fixed lattice box. A set surviving the domain difference attaches to the old support or the added sites. -/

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

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {U A H : Finset Site}

open Critical (mem_box_norm)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Real (exp)
variable {d m : ℕ}

def vicinity (d : ℕ) (x : Site) := (box d).image (x + ·)

def anchors (d : ℕ) (X Y : Finset Site) := (X ∪ Y).biUnion (vicinity d)

theorem near_self (d : ℕ) (x : Site) : x ∈ vicinity d x := by
  exact mem_image.mpr ⟨0,mem_box_norm.mpr (by simp),add_zero _⟩

theorem near_card (d : ℕ) (x : Site) : (vicinity d x).card ≤ (box d).card :=
  card_image_le

theorem anchors_card (d : ℕ) (X Y : Finset Site) :
    (anchors d X Y).card ≤ (X.card + Y.card) * (box d).card := by
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => near_card d i).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_union_le X Y)

theorem far_enough (hr : 0 < r) (hd : u+u ≤ r*d) (x y : Site) (hy : y ∉ vicinity d x) :
    u+u ≤ ‖r • embed x - r • embed y‖ := by
  have h : y-x ∉ box d := fun h => hy (mem_image.mpr ⟨y-x,h,by abel⟩)
  rw [← smul_sub,← map_sub,norm_smul_of_nonneg hr.le,embed_norm,norm_sub_rev]
  exact hd.trans (mul_le_mul_of_nonneg_left (lt_of_not_ge (mt mem_box_norm.mpr h)).le hr.le)

theorem Reached.attached (h : Reached r u Y X A) (hr : 0 < r) (hd : u+u ≤ r*d) :
    Attached (vicinity d) (anchors d X Y) A := by
  intro U hu hne
  by_contra hn
  have hg (i) (hi : i ∈ U) (j) (hj : j ∈ (X ∪ Y) ∪ A) (hnj : j ∉ U) :
      i ∉ vicinity d j := by
    intro hij
    rcases mem_union.mp hj with ht|ht
    · exact hn ⟨i,hi,.inl (mem_biUnion.mpr ⟨j,ht,hij⟩)⟩
    exact hn ⟨i,hi,.inr ⟨j,ht,hnj,hij⟩⟩
  let H := ((X ∪ Y) ∪ A) \ U
  have hs : Gate r u Y (X ∪ A) H := by
    refine ⟨fun i hi => ?_,fun j hj i hi => ?_⟩
    · have ht := mem_union_right X hi
      refine mem_sdiff.mpr ⟨mem_union_left _ ht,fun hn' => ?_⟩
      exact hn ⟨i,hn',.inl (mem_biUnion.mpr ⟨i,ht,near_self d i⟩)⟩
    have hy := (mem_sdiff.mp hi).1
    have hU : i ∈ U := by
      by_contra h'
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr
        ⟨union_subset_union subset_union_left (Subset.refl A) hy,h'⟩)
    exact far_enough hr hd _ _ (hg i hU j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2)
  obtain ⟨i,hi⟩ := hne
  exact (mem_sdiff.mp (h H hs (hu hi))).2 hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
