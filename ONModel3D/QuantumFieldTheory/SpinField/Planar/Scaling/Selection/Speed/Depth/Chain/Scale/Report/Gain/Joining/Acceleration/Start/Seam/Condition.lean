module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Spacious

/-! The change of price preserves placement and every geometric margin. Choose the new numerical allowance after changing the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

variable {G : Frame κ}

theorem templates (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) (he : G.ends = F.ends)
    (h : Slot.Placement F u) : Slot.Placement G u := by
  cases F
  cases G
  dsimp only at hp hl ha he
  subst_vars
  exact ⟨h.lattice,h.localWord⟩

theorem allowance (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) (h : Ample F T K) :
    ∃ M : ℝ, 0 ≤ M ∧ Ample G T M := by
  have hm := h.margins
  have he : G.ratio = F.ratio := by simp only [Frame.ratio,hp,hl]
  obtain ⟨M,hM,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (rates (geometry G) (dimensions T) (capSize (geometry G)))).exists
  refine ⟨M,hM,⟨hm.core,?_,?_,?_,?_,?_,?_,hm.grid⟩,hb⟩
  · change 32*G.protect ≤ G.period^T.hollow
    rw [hp,ha]; exact hm.shell
  · change 64*G.protect^2*G.period ≤ G.period^T.margin
    rw [hp,ha]; exact hm.margin
  · change 16*G.protect ≤ G.period^T.apart
    rw [hp,ha]; exact hm.pair
  · change 32*G.protect*G.period^T.hollow ≤ G.period^T.fine
    rw [hp,ha]; exact hm.fine
  · change 32*G.protect*G.period^T.hollow ≤ G.period^T.finer
    rw [hp,ha]; exact hm.finer
  change 32*G.protect*G.ratio.val*G.period^T.hollow ≤ G.period^T.soft
  rw [hp,ha,he]
  exact hm.soft

theorem setup (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) (he : G.ends = F.ends)
    (h : Ample F T K) (hf : Fit G) (hx : Slot.Placement F (1/3))
    (hr : 0 < r) (hu : r/2 < u) (hu' : u ≤ 1) :
    ∃ M b : ℝ, 0 ≤ M ∧ Ample G T M ∧ Start.Contact.Setup G T u ∧ Transfer.Bulk.Size G u r b := by
  obtain ⟨M,hM,hA⟩ := allowance hp hl ha h
  obtain ⟨b,hb⟩ := Transfer.Bulk.size_exists hf hr hu
  exact ⟨M,b,hM,hA,⟨⟨M,hA⟩,hf,templates hp hl ha he hx,hu'⟩,hb⟩

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
