module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Box

/-! Select a collar outside the prescribed block and clear of all active background sites. For fixed activation and inverse orders its radius is independent of the ambient domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Initial (Tested)
open Support (Space Fiber point)
open Precision.Circuit
open Precision.Circuit.Board (RoomFor)
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open Mask (sectionMap blank)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {θ : Wide} {r u v w : ℝ}
    {L X Y Z V : Finset Site} {i : Site}
    {R : Table.Map (Fiber F w r V)} (hR : Symmetric θ R)
    (hr : 0 < r) (hw : r/2 ≤ w) (hp : 1 ≤ F.protect) (hs : r/2 < 1/2)
    {p : Site → Space F (r/2) r {0}}

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Shield.Frontier.Letter.Activation.Record.Exterior.Collar (box_margin free_shell)

variable {m n k : ℕ} {A : Finset Site}

def reach (m k n : ℕ) := m + (k+1)*((n+1)*4)

include hr in
theorem collar (hu : w ≤ r) (hV : box (reach m k n) ⊆ V) (hA : A.card ≤ k) :
    ∃ q, m ≤ q ∧ box (q+(n+1)*4) ⊆ V ∧
      ∃ Y : Finset Site, Disjoint (box (q+(n+1)*4)) Y ∧
        RoomFor r w w w (box q) Y V ∧
        ∀ i ∈ V \ (box q ∪ Y), i ∉ box m ∧ i ∉ A := by
  obtain ⟨q,hq,hv,he⟩ := free_shell m ((n+1)*4) k A hA
  have hx := (Critical.Cut.box_subset hv).trans hV
  let Y := V \ box (q+(n+1)*4)
  have hd : w+w ≤ r * ((n+1)*4:ℕ) := by
    have hl : (2:ℝ) ≤ ((n+1)*4:ℕ) := by exact_mod_cast (by omega : 2 ≤ (n+1)*4)
    exact (show w+w ≤ r*2 by linarith only [hu]).trans (mul_le_mul_of_nonneg_left hl hr.le)
  have hm := box_margin (p := q) hr hd
  refine ⟨q,hq,hx,Y,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h,
    ⟨hm.sub.trans hx,sdiff_subset,le_rfl,le_rfl,fun i hi j hj =>
      hm.gap i hi j (mem_sdiff.mp hj).2⟩,?_⟩
  intro i hi
  obtain ⟨hi,h₀⟩ := mem_sdiff.mp hi
  have hg : i ∉ box q := fun h => h₀ (mem_union_left _ h)
  have hh : i ∈ box (q+(n+1)*4) := by
    by_contra hh
    exact h₀ (mem_union_right _ (mem_sdiff.mpr ⟨hi,hh⟩))
  exact ⟨fun h => hg (Critical.Cut.box_subset hq h),fun h => hg (he i h hh)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning
end
