module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The site recording an insertion survives refinement and deletion. On an inside split it may be chosen to be the single site of the inner graph. -/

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

open Start.Contact (Setup entry output_carrier)

def Registered (F : Frame κ) (b r : ℝ) (X : Finset Site) (w : Flow.Family) (q : Flow.Sphere) :=
  Carrier F b r X w ∧ ∃ x ∈ X, Kept F b r x q

theorem halo_registered (p : Setup F T b) (hw : Carrier F b r X w) {m : ℕ}
    (hm : IsPoint w m) {y : Point 2} (hy : ((entry m w,n),y) ∈ F.shells T) :
    let v := F.husk T (entry m w,n)
    Registered F b r X v (F.around T.fine v y) := by
  obtain ⟨_,ha⟩ := p.ample
  refine ⟨?_,_,halo_kept p hw hm hy⟩
  let l : Fin w.1 := ⟨m,hm.1⟩
  have he : Start.Contact.leg w m = w.2 l := slot_eq w l 0
  have hz : (w.2 l).marks = 0 := by rw [← he]; exact hm.2
  simp only [Start.Contact.entry,he]
  exact output_carrier ha p.fit p.templates hw hz (.inl (w.2 l).color) n

namespace Registered

variable (h : Registered F b r X w q) (hf : Fit F)
    (hp : Slot.Placement F (1/3))

include h hf

theorem refine_points (m : ℕ) :
    Registered F b r X (each (Flow.yield F.protect (F.finer m)) q w) q :=
  ⟨Passage.refine_points hf h.1 q m,h.2⟩

theorem drop (hc : Room.Cut F.protect F.ratio.val w s n a) :
    Registered F b r X (unmark F.ratio.val F.ratio.property s w) q :=
  ⟨Passage.drop hc hf h.1,h.2⟩

include hp

theorem outer (hc : Room.Cut F.protect F.ratio.val w s n a) (i : Fin F.ends.count) :
    Registered F b r X (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner i).at F.ends.unit s)) q := by
  obtain ⟨x,hx,hs⟩ := kept hc h.1
  exact ⟨Passage.outer hc hf hp h.1 hs hx i,h.2⟩

theorem inner (hc : Room.Cut F.protect F.ratio.val w s n a)
    (ht : 8*q.2.val ≤ s.2.val) (hi : radius (q.1-s.1) < s.2.val) :
    ∃ x ∈ X, Kept F b r x s ∧ Kept F b r x q ∧
      ∀ i, Registered F b r {x}
        (join (innerPart F.ratio.val s w) ((F.ends.outer i).at F.ends.unit s)) q := by
  obtain ⟨x,hx,hs⟩ := kept hc h.1
  have hq := hs.inside hf hi ht
  exact ⟨x,hx,hs,hq,fun i => ⟨Passage.inner hc hf hp h.1 hs i,
    x,Finset.mem_singleton_self x,hq⟩⟩

end Registered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
