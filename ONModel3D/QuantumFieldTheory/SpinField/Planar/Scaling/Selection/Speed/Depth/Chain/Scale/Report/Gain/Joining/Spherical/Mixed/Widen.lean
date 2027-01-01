module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Expand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the next period radius for a common-chart chain. Taking
the larger radius leaves the entire original hole available.
The printed rear at that radius is handled in the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
variable {κ : Type} (F : Frame κ) (q : Sphere)

def pitch (F : Frame κ) (q : Sphere) : Sphere :=
  (q.1,F.tone (F.octave q.2.val + 1))

def OnGrid (F : Frame κ) (q : Sphere) : Prop :=
  F.period^F.octave q.2.val = q.2.val

theorem pitch_center : (pitch F q).1 = q.1 := rfl

theorem pitch_range :
    q.2.val ≤ (pitch F q).2.val ∧ (pitch F q).2.val ≤ F.period*q.2.val := by
  have ho := Room.octave_bounds F q.2.property
  change _ ≤ F.period^(F.octave q.2.val + 1) ∧ F.period^(F.octave q.2.val + 1) ≤ _
  rw [zpow_add₀ F.period_pos.ne',zpow_one,mul_comm F.period q.2.val]
  exact ⟨ho.2.le,mul_le_mul_of_nonneg_right ho.1 F.period_pos.le⟩

theorem pitch_grid : OnGrid F (pitch F q) :=
  Slot.tuned_of_power F (p := F.octave q.2.val + 1) rfl

variable {F q}

theorem OnGrid.next (hg : OnGrid F q) (n : ℕ) :
    OnGrid F (Book.sphere F.ratio q n) := by
  refine Slot.tuned_of_power F (p := F.octave q.2.val + (F.long*n:ℕ)) ?_
  rw [zpow_add₀ F.period_pos.ne',zpow_natCast,pow_mul,
    show F.period^F.octave q.2.val = q.2.val from hg]
  rfl

theorem OnGrid.ring (hg : OnGrid F q) (n : ℕ) : F.Tuned (Network.Flow.ring q n) := by
  intro i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end

/-! The printed radius may increase by one period. Enlarge the
return disk by the same factor before testing any rear pattern. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
namespace Graph

variable {g : Graph} {D B t : ℝ} {w : Atlas.Space} (i : Fin g.word.1)

theorem Clearance.wide (hc : g.Clearance (D/2) B w)
    (ht : 0 < t) (hD : 16*t ≤ D) (hB : 1 ≤ B) (hw : ‖w‖ = 1)
    (hs : 2 ≤ D)
    (y : Point 2) (hy : radius (y-((g.place w).2 i).center) ≤
      4*t * ((g.place w).2 i).last B) :
    dist (Atlas.chart w y) (g.point i) ≤ 8*t * g.finalScale B i := by
  have hx := hc.safe (by linarith only [hs]) hB
  have hd := hc i
  rw [hx.pole_distance hB hw i] at hd
  have hp := final_pos (g := g) hB i
  have hl : 4*t * g.finalScale B i ≤ g.slope w i := by
    linarith only [hd,mul_le_mul_of_nonneg_right hD hp.le]
  have he := mul_le_mul_of_nonneg_left hy (Atlas.unit_pos ((g.place w).2 i).center).le
  rw [mul_left_comm (Atlas.unit _),g.place_final] at he
  rw [← hx.chart hB hw i]
  exact (nearby hw (by positivity) hl he).trans_eq (by ring)

theorem Clearance.disc (hc : g.Clearance (D/2) B w) (hg : g.Internal D B)
    (ht : 0 < t) (hD : 16*t ≤ D) (hB : 1 ≤ B) (hw : ‖w‖ = 1)
    (hs : 2 ≤ D)
    (y : Point 2) (hy : radius (y-((g.place w).2 i).center) ≤
      4*t * ((g.place w).2 i).last B) :
    y ∈ Atlas.openDomain w (g.pole i) := by
  have h := hc.wide i ht hD hB hw hs y hy
  intro he
  rw [he,dist_comm] at h
  exact (mul_lt_mul_of_pos_right (by linarith only [ht,hD] : 8*t < D)
    (final_pos hB i)).not_ge ((hg i).trans h)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
