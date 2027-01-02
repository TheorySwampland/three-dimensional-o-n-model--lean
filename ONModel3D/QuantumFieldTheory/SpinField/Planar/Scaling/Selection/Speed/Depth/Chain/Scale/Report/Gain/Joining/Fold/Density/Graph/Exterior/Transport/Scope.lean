module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Transport.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Ladder
import Mathlib.Tactic.Linarith

/-! Every inner template used in the marked transfer is a proper chart at the translated clock. Its shape expense is independent of the radius of the sphere carrying it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network Critical
open WordJet (Direction)
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book Leg placeLeg affine)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {g : Sphere}
    {c : Option (Fin F.ends.count)} {j : ℕ} {z : Point 2}

open Network.Flow (Fit pad expense)
open Network.Flow.Room (Ample Margins capSize)
open Graph.Exterior.Charge (scene hull region index)
open Real (exp log)
open Graph.Exterior.Measured
open Flow.Mark.Book (sphere)
open Flow.Joint.Density.Annulus (remote)
variable {t : ℤ} {A B W : ℝ} {m : ℕ}

def charges (F : Frame κ) :=
  Flow.Room.fee F.ratio.val (capSize F) 4 (4/F.ends.unit.val) + 2 + 1

theorem support_cost (hf : Fit F) (l : ℕ) (i : Fin F.ends.count) :
    expense F.ratio.val (pattern F l i).2 ≤ charges F := by
  let q := sphere F.ratio Frame.unit l
  have hs := (Flow.Room.fits_inner hf i).cluster hf (Flow.Room.inner_size F i) q
  have hh := (hs.constant_cost F.ratio_ge).size
  change expense F.ratio.val (pad (pattern F l i) q).2 ≤
    (0:ℝ) + (Flow.Room.fee F.ratio.val (capSize F) 4 (4/F.ends.unit.val) + 2) at hh
  rw [zero_add] at hh
  exact (Flow.Room.pad_loss (pattern F l i) q F.ratio.val).size.trans
    (add_le_add hh le_rfl)

def universal (F : Frame κ) := ∑ i, Measured.Control.inner F i

theorem support_height (F : Frame κ) (l : ℕ) (i : Fin F.ends.count) :
    Time.Enclosed F (universal F + l*log F.ratio.val) 0 (pattern F l i) := by
  have h : Time.Fits (l*log F.ratio.val) (sphere F.ratio Frame.unit l) := by
    change |log (1*F.ratio.val^l)| ≤ _
    rw [one_mul,Real.log_pow,abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge))]
  exact (h.template F (F.ends.inner i) F.ends.unit).mono
    (add_le_add (Finset.single_le_sum (f := Control.inner F)
      (fun i _ => Control.inner_nonneg F i) (Finset.mem_univ i)) le_rfl)

theorem proper (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    (l : ℕ) (i : Fin F.ends.count) :
    Flow.Room.Proper F (pattern F l i) := by
  have h : ∃ p : ℤ, (sphere F.ratio Frame.unit l).2.val = F.period^p :=
    Flow.Room.power_mul (Flow.Room.unit_power F) (Flow.Room.power_ratio F l)
  exact (Flow.Room.core_enclosure hf hp h i).proper

theorem place {v : Flow.Family} (t₀ : F.Tone) (x : Point 2)
    (hr : 1 ≤ A) (ht : |(t:ℝ)| ≤ A) (hx : radius (x-Limb.origin t₀) ≤ exp A)
    (he : Time.Enclosed F A 0 v) (hs : expense F.ratio.val v.2 ≤ A)
    (hp : Flow.Room.Proper F v) :
    Control.Placed t₀ x t v (Control.allowance F * A) := by
  apply Control.placed hr ht he hs _ hp
  rw [smul_zero,add_zero]
  exact hx

theorem anchored {v : Flow.Family} (t₀ : F.Tone)
    (hr : 1 ≤ A) (ht : |(t:ℝ)| ≤ A)
    (he : Time.Enclosed F A 0 v) (hs : expense F.ratio.val v.2 ≤ A)
    (hp : Flow.Room.Proper F v) (ha : Control.allowance F * A ≤ B) :
    Control.Placed t₀ (Limb.origin t₀) t v B :=
  (place t₀ (Limb.origin t₀) hr ht
    ((Flow.Room.radial_zero _).le.trans (Real.exp_pos _).le) he hs hp).mono ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport
end
