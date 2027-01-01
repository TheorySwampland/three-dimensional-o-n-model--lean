module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Wall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The directional sum enjoys the full polar transfer on every intermediate wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


open MeasureTheory Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter (Scalar Polar)
variable {Z : Site → ℝ} {s₀ : ℝ} {i : Fin 3}

namespace Wall

variable (h : Wall F S r R)
include h


theorem layer (hz : F.Radial r Z) (i : Fin 3) :
    Forecast F (S.W*r) R (power S)
      (g.polarCost * S.Z * r^4 * terminal F S r R)
      (F.vectorLayer (Count.inner (exp F.t) r) Z i) := by
  let n := Count.inner (exp F.t) r
  have hn : 1 ≤ n := (Count.inner_bounds h.room).1
  have hp := hz.polar h.cubic n
  have hv := vectorLayer_reading S.P.free hn h.scalar.bounded h.support hp
  have hs := (hv i).support
  rw [Nat.floor_natCast] at hs
  have hw := wall_room h.room (by decide : 1 ≤ (2:ℕ))
    (show 8192*((2:ℕ):ℝ)*r ≤ S.W*r by simpa using h.width)
  have hs' : 4096*n ≤ Count.inner (exp F.t) (S.W*r) := by omega
  have ha := h.terminal_nonneg
  have hz' := S.layer_pos
  have hc := g.polarCost_pos
  refine ⟨h.mesh,⟨(hv i).bounded,⟨_,hs⟩,hp.invariant i⟩,dependsOn_box_mono hs' hs,
    (hv i).mean_zero,by positivity,?_⟩
  intro u hu
  obtain ⟨Y,O,T,hg,hT,hY⟩ := h.access
  have hm := S.layer hz h.positive h.room h.scalar.bounded h.support
  have hL := hw.trans (inner_mono F.t hu.1)
  have hl : 0 < (Count.inner (exp F.t) u:ℝ) := by
    exact_mod_cast (by omega)
  have hy := hg.polar_wall (show 0 < 4096*n by omega) hL hT
    (fun x hx => hY x ⟨hx.1,hx.2.trans
      (log_le_log hl (Nat.cast_le.mpr (inner_mono F.t hu.2)))⟩) hv hp i

  have ht := h.ratio hu (power_mem S).1 S.polar
  refine hy.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ht hc.le) hm
    (Rigid.Special.WallFilter.m_nonneg ..) (by
      have := h.last_pos; have := h.positive; have := h.positive.trans_le (h.grow.trans hu.1)
      positivity)).trans_eq ?_)
  unfold terminal
  ring

end Wall
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
