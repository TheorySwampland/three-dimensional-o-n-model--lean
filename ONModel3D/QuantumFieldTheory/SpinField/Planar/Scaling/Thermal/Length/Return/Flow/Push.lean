module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Room
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! A mesh-independent dyadic choice admits a new shell below
all the preceding ones. The two applications of the quarter-scale
bound use only the rate function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow

open Collision Filter
open FirstZero.Orbit (Cycle)
open Collision.Evolution (inward_norm)
open Collision.Ring (Stack)
open Vertical (center shellAt)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {A : Evolution.Band} {S : Stack}

private theorem profile (e : Bool) {r : ℝ} (hr : 0 < r) (hc : Γ.Comparable r Q.C) :
    Ring.ProfileAt Γ Q.C r (shellAt e Γ r) := by
  apply Ring.shell_profile_of _ Q.large (center e) (inward_norm e) hr hc
  rw [show r/16 = r/4/4 by ring]
  linarith only [Q.control.quarter hr, Q.control.quarter (show 0 < r/4 by positivity)]

theorem fits_add_at (q : Cycle) (hr : Ready q Q) (hs : FitsAt Q A S) (e : Bool) {t : ℝ}
    (ht : Q.M * |t| ≤ 1/16) (hb : Q.M * |t| + S.total Q.M ≤ Q.T) :
    ∀ᶠ r in (q.radial : Filter ℝ), FitsAt Q A (Evolution.addAt S e Γ t r) := by
  obtain ⟨c, _, hc⟩ := hs.room
  have hm := (Collision.Odd.radius_small_at Γ Q.control.small hc.pos Q.leak).filter_mono q.radial_le
  filter_upwards [q.radial_pos, hm, hr] with r hpos hsmall hcomp
  have hrc : r ≤ c := by linarith only [hsmall.1, hpos]
  have hroom := hc.mono hpos hrc
  have hinner (j : Fin S.length) : c ≤ S.radius j := by
    linarith only [hc.pos, hc.inner j]
  have hp : Ring.ProfileAt Γ Q.C r (shellAt e Γ r) :=
    profile e hpos hcomp
  exact hs.push hp (hroom.safe_ring_at e Γ) (fun j => hrc.trans (hinner j))
    (fun j => (Q.control.anti hc.pos (hinner j)).trans hsmall.2.1)
    (hs.ring_apart_at hroom e) ht hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow
