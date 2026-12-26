module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice

/-! Choose a common positive clearance after fixing the old stack.
Every sufficiently small radius then permits the next insertion,
with either endpoint and either sign of the new dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open Collision.Ring (Stack factor_antitone)
open Vertical (center ringAt)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem Fits.add (hs : Fits Q A S) (e : Bool) {t : ℝ}
    (ht : Q.M * |t| ≤ 1/16) (hb : Q.M * |t| + S.total Q.M ≤ Q.T) :
    ∀ᶠ r in (Lower.radial : Filter ℝ), Fits Q A (Evolution.add S e Δ t r) := by
  obtain ⟨c, _, hc⟩ := hs.room
  have hΔ : 0 < Δ := by linarith only [Q.regular.lower]
  have hm := (Odd.radius_small hΔ hc.pos Q.leak).filter_mono Lower.radial_le
  filter_upwards [Lower.radial_pos, hm] with r hr hsmall
  have hrc : r ≤ c := by linarith only [hsmall.1, hr]
  have hroom := hc.mono hr hrc
  have hinner (j : Fin S.length) : c ≤ S.radius j := by
    linarith only [hc.pos, hc.inner j]
  have hp : Ring.Profile Δ Q.C r (ringAt e Δ r) :=
    Ring.shell_profile Q.regular.lower Q.regular.upper Q.large (center e) (inward_norm e) hr
  exact hs.push hp (hroom.safe_ring e Δ) (fun j => hrc.trans (hinner j))
    (fun j => (factor_antitone hΔ hc.pos (hinner j)).trans hsmall.2.1)
    (hroom.ring_apart hs e) ht hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
