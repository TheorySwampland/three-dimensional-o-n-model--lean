module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Barrier
import Mathlib.Tactic.Linarith

/-! Moving the inner family by one layer is allowed. So is a single additional exterior location, even immediately next to the new cut. -/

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
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {H A Z U Y₀ Y₁ : Finset Site} {n : ℕ}

def band (r u : ℝ) (H V : Finset Site) :=
  V.filter fun j => j ∈ H ∨ ∃ i ∈ H, ‖r • embed i - r • embed j‖ < u+u

theorem band_in : band r u H V ⊆ V := filter_subset ..

namespace Barrier

variable (h : Barrier r u Z Y V H) (hu : 0 ≤ u)

include h hu

theorem margin : Margin r u H (band r u H V) := by
  refine ⟨fun i hi => mem_filter.mpr ⟨h.inside hi,.inl hi⟩,fun i hi j hj => ?_⟩
  by_cases hv : j ∈ V
  · exact le_of_not_gt fun ht => hj (mem_filter.mpr ⟨hv,.inr ⟨i,hi,ht⟩⟩)
  exact (le_add_of_nonneg_right (add_nonneg hu hu)).trans
    (h.gap i hi j (.inr hv) fun he => hv (h.inside he))

theorem split (hyV : Y ⊆ V) : RoomFor r u u u (band r u H V) (Y \ H) V := by
  refine ⟨band_in,?_,le_rfl,le_rfl,?_⟩
  · exact sdiff_subset.trans hyV
  intro x hx y hy
  have hy' := mem_sdiff.mp hy
  have hy₀ (i : Site) (hi : i ∈ H) := h.gap i hi y (.inl hy'.1) hy'.2
  rcases (mem_filter.mp hx).2 with he|⟨i,hi,hx'⟩
  · exact (le_add_of_nonneg_right (add_nonneg hu hu)).trans (hy₀ x he)
  have hh := norm_sub_le_norm_sub_add_norm_sub (r • embed i) (r • embed x) (r • embed y)
  linarith only [hy₀ i hi,hx',hh]

end Barrier

local notation "H₀" => core r u Z Y V

namespace Buffered

variable (h : Buffered r u (n+1) Z Y V)

include h

theorem outer (A : Finset Site) (ha : A.card ≤ 1) :
    Buffered r u n (H₀) ((Y \ H₀) ∪ A) V := by
  intro B hb
  obtain ⟨H,hH⟩ := h (A ∪ B) ((card_union_le ..).trans (by omega))
  have hz := (hH.mono hH.sub subset_union_left).minimal
  refine ⟨H,hH.mono hz ?_⟩
  rw [union_assoc]
  exact union_subset_union sdiff_subset (Subset.refl _)

theorem inner (hu : 0 ≤ u) :
    Buffered r u n (band r u (H₀) V) (Y \ H₀) V := by
  intro B hb
  refine ⟨hull r u Z (Y ∪ B) V,hull_barrier ?_ (union_subset_union sdiff_subset (Subset.refl _))⟩
  intro x hx
  obtain ⟨H,hH⟩ := h (insert x B) ((card_insert_le ..).trans (Nat.succ_le_succ hb))
  have hz := (hH.mono hH.sub subset_union_left).minimal
  have hh := hH.mono hH.sub
    (union_subset_union (Subset.refl Y) (subset_insert x B))
  apply hh.maximal
  rcases (mem_filter.mp hx).2 with h₀|⟨y,hy,hx'⟩
  · exact hz h₀
  by_contra he
  have hp := hH.gap y (hz hy) x (.inl (mem_union_right _ (mem_insert_self ..))) he
  linarith only [hu,hx',hp]

end Buffered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
