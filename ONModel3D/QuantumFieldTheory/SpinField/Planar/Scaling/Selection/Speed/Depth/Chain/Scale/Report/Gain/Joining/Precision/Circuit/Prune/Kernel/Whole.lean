module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Word
import Mathlib.Tactic.Linarith

/-! The global code remembers the outer item that contains each of its surviving magnetic pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch)
open Diagram.Forest (children)
open Product (clearance clearance_spec aperture aperture_bounds aperture_pos)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] {s : Shape} (b : Book κ) (F : Frame κ)
    (L : Mark.Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ)) (x : Diagram.Data s)
local notation "Λ" => b.labels F.ratio x
local notation "ε₀" => clearance b
local notation "a₀" => aperture b
local notation "Γ" => children F.protect F.ratio.val x univ
local notation "ℬ" => Cut.Scheme.branch (b.scheme s) F.protect F.ratio.val x

open Network.Flow.Mark.Tree (nodes)
open Network.Diagram (center first last size)
open Letter.Packet.Field.Annulus (beyond)

variable {W : Family} {c β : ℝ} {𝒟 : Set Item}

def ByItem (c β : ℝ) (𝒟 : Set Item) (v : Leg) :=
  ∃ p ∈ 𝒟, contained c p.center (p.last β) v

theorem ByItem.outside {v : Leg} (h : ByItem c β 𝒟 v) (hβ : 1 ≤ β)
    {y : Point 2} (hy : ∀ p ∈ 𝒟, 2 * p.last β ≤ radius (y-p.center)) :
    y ∈ beyond v.1 (width c v) := by
  obtain ⟨p,hp,hv⟩ := h
  unfold contained at hv
  change width c v ≤ radius (y-v.1)
  linarith only [hv,Diagram.radius_triangle y v.1 p.center,hy p hp,(p.last_pos hβ).le]

variable {F x}

theorem state_pieces (ha : Fit F) (hw : Legal F.protect F.ratio.val W.2) :
    b.state L D F W ∈ pieces (a₀) (ByItem (a₀) F.ratio.val (nodes W : Set Item)) := by
  let y := Mark.Tree.data W
  have hv : Diagram.Valid F.protect F.ratio.val y :=
    valid_draw ha.one F.ratio_ge ha.ratio (P := kinds W) (fun _ => rfl) hw
  have hm := clearance_spec b
  have hg : Geometry.Guard F.ratio.val (ε₀) y (b.code F W)
      (fun u => ByItem (a₀) F.ratio.val (nodes W : Set Item) (b.labels F.ratio y u)) := by
    refine Geometry.merge (p := none) hv (one_lt_two.trans_le (Book.bound ha)) ha.ratio hm.positive.le
      (fun i _ => hm.branch b.base hv (Book.bound ha) ha.ratio b.small i) ?_
    intro i _ u hu
    have he : (Mark.Tree.item y i).last F.ratio.val =
        size F.ratio.val y (last i) := by cases i <;> rfl
    refine ⟨Mark.Tree.item y i,?_,?_⟩
    · change Mark.Tree.item (Mark.Tree.data W) i ∈ nodes W
      rw [← Mark.Tree.items_draw,Mark.Tree.mem_items]
      exact ⟨i,rfl⟩
    rw [Mark.Tree.item_center,he]
    exact label_inside hu
  exact guarded_pieces L D hg (fun _ hu => hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
