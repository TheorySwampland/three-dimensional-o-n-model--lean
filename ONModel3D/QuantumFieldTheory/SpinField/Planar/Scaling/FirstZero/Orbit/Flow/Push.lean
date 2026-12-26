module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice

/-! Every sufficiently small returning radius fits inside the
previous stack, with either sign for the new dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision Filter
open Collision.Evolution (Fits FitsAt Budget BudgetAt Band inward_norm)
open Collision.Ring (Stack)
open Vertical (center shellAt)

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack}

theorem fits_add_at (q : Cycle) (hr : Ready q Q) (hs : FitsAt Q A S) (e : Bool) {t : ℝ}
    (ht : Q.M * |t| ≤ 1/16) (hb : Q.M * |t| + S.total Q.M ≤ Q.T) :
    ∀ᶠ r in (q.radial : Filter ℝ), FitsAt Q A (Evolution.addAt S e Γ t r) := by
  obtain ⟨c, _, hc⟩ := hs.room
  have hm := (Odd.radius_small_at Γ Q.control.small hc.pos Q.leak).filter_mono q.radial_le
  filter_upwards [q.radial_pos, hm, hr] with r hpos hsmall hcomp
  have hrc : r ≤ c := by linarith only [hsmall.1, hpos]
  have hroom := hc.mono hpos hrc
  have hinner (j : Fin S.length) : c ≤ S.radius j := by
    linarith only [hc.pos, hc.inner j]
  have hp : Ring.ProfileAt Γ Q.C r (shellAt e Γ r) :=
    Ring.shell_profile_at Q.control Q.large (center e) (inward_norm e) hpos hcomp
  exact hs.push hp (hroom.safe_ring_at e Γ) (fun j => hrc.trans (hinner j))
    (fun j => (Q.control.anti hc.pos (hinner j)).trans hsmall.2.1)
    (hroom.ring_apart_at hs e) ht hb

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem fits_add (q : Cycle) (hs : Fits Q A S) (e : Bool) {t : ℝ}
    (ht : Q.M * |t| ≤ 1/16) (hb : Q.M * |t| + S.total Q.M ≤ Q.T) :
    ∀ᶠ r in (q.radial : Filter ℝ), Fits Q A (Evolution.add S e Δ t r) :=
  (fits_add_at q (ready_power q Q) hs.general e ht hb).mono fun _ hp => hp.original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow
