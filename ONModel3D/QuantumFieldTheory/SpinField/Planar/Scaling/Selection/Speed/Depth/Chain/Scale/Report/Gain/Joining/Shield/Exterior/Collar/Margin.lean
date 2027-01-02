module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Split

/-! A finite collar sufficient for a prescribed order. Advancing the inner input or advancing the exterior test each leaves a collar for the remaining order. -/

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

theorem grow (h : RoomFor r u u u X Y V) (hv : V ⊆ L) :
    RoomFor r u u u X Y L :=
  ⟨h.fst.trans hv,h.snd.trans hv,h.left,h.right,h.gap⟩

structure Margin (r u : ℝ) (X L : Finset Site) : Prop where
  sub : X ⊆ L
  gap : ∀ x ∈ X, ∀ y ∉ L, u+u ≤ ‖r • embed x - r • embed y‖

theorem Margin.outer (h : Margin r u X L) (hl : L ⊆ V) :
    RoomFor r u u u (V \ L) X V :=
  RoomFor.swap ⟨h.sub.trans hl,sdiff_subset,le_rfl,le_rfl,
    fun x hx y hy => h.gap x hx y (mem_sdiff.mp hy).2⟩

theorem Margin.inner (h : Margin r u X L) (hl : L ⊆ V) (hy : Y ⊆ V)
    (hd : Disjoint L Y) : RoomFor r u u u X Y V :=
  ⟨h.sub.trans hl,hy,le_rfl,le_rfl,fun x hx y hy => h.gap x hx y
    (fun h' => disjoint_left.mp hd h' hy)⟩

theorem Margin.shrink (h : Margin r u X L) (hr : R ⊆ X) :
    Margin r u R L :=
  ⟨hr.trans h.sub,fun x hx => h.gap x (hr hx)⟩

theorem divide_set (V L : Finset Site) :
    ∀ j ∈ V, j ∈ L ↔ j ∉ V \ L := by
  intro j hj
  exact ⟨fun h h' => (mem_sdiff.mp h').2 h,
    fun h => Classical.byContradiction fun h' => h (mem_sdiff.mpr ⟨hj,h'⟩)⟩

theorem Margin.enlarge (h : Margin r u X L) (hl : L ⊆ V) : Margin r u X V :=
  ⟨h.sub.trans hl,fun x hx y hy => h.gap x hx y (fun h' => hy (hl h'))⟩

def Covers (r u : ℝ) : ℕ → Finset Site → Finset Site → Prop
  | 0, X, V => Margin r u X V
  | k+1, X, V => ∃ L, Covers r u k X L ∧ Covers r u k L V

theorem Covers.margin {k : ℕ} (h : Covers r u k X V) : Margin r u X V := by
  induction k generalizing X V with
  | zero => exact h
  | succ k ih =>
    obtain ⟨L,hl,ht⟩ := h
    exact (ih hl).enlarge (ih ht).sub

theorem Covers.sub {k : ℕ} (h : Covers r u k X V) : X ⊆ V := h.margin.sub


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
