module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Distant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The single extra invariant beyond the priced opening is the buffer at the selected sphere. At entry the local carrier and the clearance estimate supply it for each refinement branch. -/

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

structure SiteOpen (F : Frame κ) (K b r : ℝ) (X : Finset Site)
    (n : ℕ) (w : Flow.Family) (q : Flow.Sphere) : Prop where
  registered : Registered F b r X w q
  opens : Opens F K n (w,q)
  buffer : Buffered F.protect F.ratio.val q w

structure SiteInput (F : Frame κ) (T : Tuning κ) (K b r : ℝ) (X : Finset Site)
    (w : Flow.Family) (q : Flow.Sphere) : Prop where
  registered : Registered F b r X w q
  sound : SoundAt F T K (w,q)
  entry : Entry F.protect F.ratio.val q (F.finer T.finer) w

namespace SiteInput

variable (h : SiteInput F T K b r X w q)
include h

theorem untouched (hz : F.touched (tag (w,q)) = 0) :
    SiteOpen F K b r X T.depth w q :=
  ⟨h.registered,h.sound.untouched hz,h.entry.before hz⟩

theorem changed (hf : Fit F) (hz : F.touched (tag (w,q)) ≠ 0) :
    SiteOpen F K b r X T.depth (F.yielded T.finer (tag (w,q))).1 q :=
  ⟨h.registered.refine_points hf T.finer,h.sound.changed hz,h.entry.after (of_fit hf).pos.le⟩

end SiteInput

variable (h : Ample F T K) (hf : Fit F) (hp : Slot.Placement F (1/3)) {y : Point 2}

include h hf hp

theorem site_input (hw : Registered F b r X w (F.around T.fine w y)) (hy : Avoids F T w y) :
    SiteInput F T K b r X w (F.around T.fine w y) :=
  ⟨hw,h.around hf hp ⟨hw.1.1,hw.1.2.1⟩ hy,h.margins.entry hf hw.1.1 hy⟩

theorem bulk_input (hw : Carrier F b r X w) (hy : ((w,s),y) ∈ F.bulkSet T)
    (hq : ∃ x ∈ X, Kept F b r x (F.around T.fine w y)) :
    SiteInput F T K b r X w (F.around T.fine w y) :=
  site_input h hf hp ⟨hw,hq⟩ (h.margins.avoids hy)

theorem halo_input (hb : b ≤ 1) (hw : Carrier F b r X w) {m : ℕ} (hm : IsPoint w m)
    (hy : ((Start.Contact.entry m w,n),y) ∈ F.shells T) :
    let v := F.husk T (Start.Contact.entry m w,n)
    SiteInput F T K b r X v (F.around T.fine v y) := by
  let p : Start.Contact.Setup F T b := ⟨⟨K,h⟩,hf,hp,hb⟩
  refine site_input h hf hp (halo_registered p hw hm hy) ?_
  let q := Start.Contact.entry m w
  have he : Start.Contact.entry m w = (q.1,q.2.1,q.2.2) := rfl
  rw [he,h.margins.husk_eq]
  exact (h.margins.contact hf hy).avoids hf (entry_clear hw hf hm) n q.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
