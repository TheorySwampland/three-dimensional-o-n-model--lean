module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Margin

/-! A separating region absorbs all occupied sites near its inside. Requiring separation after any fixed number of extra sites gives a collar measured by the number of insertions. -/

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

structure Barrier (r u : ℝ) (Z Y V H : Finset Site) : Prop where
  sub : Z ⊆ H
  inside : H ⊆ V
  gap : ∀ i ∈ H, ∀ j, j ∈ Y ∨ j ∉ V → j ∉ H →
    (u+u)+(u+u) ≤ ‖r • embed i - r • embed j‖

def Buffered (r u : ℝ) (n : ℕ) (Z Y V : Finset Site) : Prop :=
  ∀ B : Finset Site, B.card ≤ n → ∃ H, Barrier r u Z (Y ∪ B) V H

theorem Barrier.mono (h : Barrier r u Z Y V H) (hz : U ⊆ H) (hy : A ⊆ Y) :
    Barrier r u U A V H :=
  ⟨hz,h.inside,fun i hi j hj => h.gap i hi j (hj.imp_left (fun h' => hy h'))⟩

theorem Buffered.exists_barrier (h : Buffered r u n Z Y V) :
    ∃ H, Barrier r u Z Y V H := by
  simpa only [union_empty] using h ∅ (Nat.zero_le _)

def core (r u : ℝ) (Z Y V : Finset Site) :=
  V.filter fun i => ∀ H, Barrier r u Z Y V H → i ∈ H

theorem Barrier.minimal (h : Barrier r u Z Y V H) : core r u Z Y V ⊆ H :=
  fun _ hi => (mem_filter.mp hi).2 H h

theorem Buffered.core_barrier (h : Buffered r u n Z Y V) :
    Barrier r u Z Y V (core r u Z Y V) := by
  obtain ⟨H,hH⟩ := h.exists_barrier
  refine ⟨fun i hi => mem_filter.mpr ⟨hH.inside (hH.sub hi),fun _ ht => ht.sub hi⟩,
    filter_subset ..,fun i hi j hj he => ?_⟩
  have ht : ∃ A, Barrier r u Z Y V A ∧ j ∉ A := by
    by_cases hV : j ∈ V
    · by_contra! ha
      exact he (mem_filter.mpr ⟨hV,ha⟩)
    exact ⟨H,hH,fun h' => hV (hH.inside h')⟩
  obtain ⟨A,hA,ha⟩ := ht
  exact hA.gap i (hA.minimal hi) j hj ha

def hull (r u : ℝ) (Z Y V : Finset Site) :=
  V.filter fun i => ∃ H, Barrier r u Z Y V H ∧ i ∈ H

theorem Barrier.maximal (h : Barrier r u Z Y V H) : H ⊆ hull r u Z Y V :=
  fun _ hi => mem_filter.mpr ⟨h.inside hi,H,h,hi⟩

theorem hull_barrier (h : U ⊆ hull r u Z Y V) (hy : A ⊆ Y) :
    Barrier r u U A V (hull r u Z Y V) := by
  refine ⟨h,filter_subset ..,fun i hi j hj he => ?_⟩
  obtain ⟨H,hH,hi⟩ := (mem_filter.mp hi).2
  exact hH.gap i hi j (hj.imp_left (fun h' => hy h')) fun h' => he (hH.maximal h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
