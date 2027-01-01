module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Edit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Register the contact insertion at the original magnetic leg, for any chosen carrier. A restriction of the set of sites may supply its own witness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

open Start.Contact (Setup cell cell_inside leg entry)
open Support (Fiber)

variable {y : Point 2} {m : ℕ}

theorem entry_kept (hw : Carrier F b r X w) (hf : Fit F) (hm : IsPoint w m) :
    cell F b r X (leg w m) ∈ X ∧
      Kept F b r (cell F b r X (leg w m)) (entry m w).2.1 := by
  let l : Fin w.1 := ⟨m,hm.1⟩
  have he : leg w m = w.2 l := slot_eq w l 0
  rw [Start.Contact.entry,he]
  obtain ⟨hx,hl⟩ := cell_inside hw l
  exact ⟨hx,(add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((w.2 l).first_le F.ratio_ge) (of_fit hf).pos.le)).trans_lt hl⟩

theorem entry_clear (hw : Carrier F b r X w) (hf : Fit F) (hm : IsPoint w m) :
    ClearAt F (entry m w).1 (entry m w).2.1 :=
  Proper.point ⟨hw.1,hw.2.1⟩ hf hm

theorem halo_kept (p : Setup F T b) (hw : Carrier F b r X w) (hm : IsPoint w m)
    (hy : ((entry m w,n),y) ∈ F.shells T) :
    cell F b r X (leg w m) ∈ X ∧
    Kept F b r (cell F b r X (leg w m)) (F.around T.fine (F.husk T (entry m w,n)) y) := by
  obtain ⟨_,ha⟩ := p.ample
  obtain ⟨hx,hq⟩ := entry_kept hw p.fit hm
  exact ⟨hx,shell_kept ha.margins p.fit (entry_clear hw p.fit hm) hq hy⟩

theorem halo_cell (p : Setup F T b) (w : Fiber F b r X) (hm : IsPoint w.val m)
    (hy : ((entry m w.val,n),y) ∈ F.shells T) :
    Kept F b r (cell F b r X (leg w.val m)) (F.around T.fine (F.husk T (entry m w.val,n)) y) :=
  (halo_kept p w.property hm hy).2

theorem halo_price (p : Setup F T b) (hw : Carrier F b r X w) (hm : IsPoint w m)
    (hy : ((entry m w,n),y) ∈ F.shells T) (η : Wide) :
    let v := F.husk T (entry m w,n)
    Slot.price F η.val (pad v (F.around T.fine v y)) ≤ anchorCost F T * Slot.price F η.val v := by
  obtain ⟨_,ha⟩ := p.ample
  exact shell_price ha.margins p.fit p.small (entry_clear hw p.fit hm) (entry_kept hw p.fit hm).2 hy η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
