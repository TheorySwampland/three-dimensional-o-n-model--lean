module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical visit covers all prediction walls up to the truncation radius. -/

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
variable {W : Source.Lattice.Window} {D p t : ℝ}
variable (h : Packet F S W M a q p D l)
include h

theorem lower (hr : W.a ≤ r) :
    128 ≤ r*exp F.t ∧ l ≤ r/64 ∧ exp (-(g.c*M)) ≤ r/64 := by
  have hl := h.aperture.trans (h.inner.trans h.outer)
  have hu := mul_le_mul_of_nonneg_left hr S.fraction.1.le
  have h₀ := (exp_pos _).trans_le h.range
  have hp := pos_of_mul_pos_right (h₀.trans_le (hl.trans hu)) S.fraction.1.le
  have he := mul_le_mul_of_nonneg_right S.fraction.2 hp.le
  unfold δ at he
  have hv : l ≤ r/64 := by linarith only [hl,hu,he,hp]
  have hg := mul_nonneg g.rate.le h.depth
  exact ⟨(Near.depth_scale h).trans (mul_le_mul_of_nonneg_right hr (exp_pos _).le),
    hv,(exp_le_exp.mpr (by linarith only [hg])).trans (h.range.trans hv)⟩

theorem build (hr : W.a ≤ r) (hw : S.W*r ≤ R) (hd : R ≤ exp (g.c*M)) :
    Wall F S r R := by
  obtain ⟨L,hL,Y,O,T,hg,hT,hY⟩ := h.common
  obtain ⟨hm,hv,he⟩ := lower h hr
  have hp : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm) (exp_pos _).le
  have h₁ := (mul_le_mul_of_nonneg_right S.wide.2 hp.le).trans hw
  have hl : l ≤ r := by linarith only [hv,hp]
  have hx : r ≤ R := by linarith only [hp,h₁]
  have h₀ := h.primitive.reading (r/64) ⟨he,by linarith only [hx,hd,hp]⟩

  have hy := h₀.mono (half_le_self (by positivity))
  have hc : DependsOn F.A (box (Count.inner (exp F.t) r) : Set Site) := hy.support
  refine ⟨hm,hw,hL.start.trans (inner_mono F.t hl),⟨hy.bounded,⟨_,hc⟩,hL.scalar.invariant⟩,
    hL.scalar,hc,Y,O,T,hg,?_⟩
  have ha := (Count.inner_bounds hm).2.2
  have ht : L ≤ log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)) := by
    have h₁ : 0 < (Count.inner (exp F.t) r : ℝ) := by linarith only [ha,hm]
    have h₂ := hL.initial.trans hl
    rw [exp_sub,div_le_iff₀ (exp_pos _)] at h₂
    rw [Nat.cast_mul,Nat.cast_ofNat,le_log_iff_exp_le (by positivity)]
    linarith only [ha,h₂,h₁]
  have hu : log (Count.inner (exp F.t) R) ≤ F.t + g.c*M := by
    obtain ⟨hn,hb,-⟩ := Count.inner_bounds (hm.trans (mul_le_mul_of_nonneg_right hx (exp_pos _).le))
    have hn' : 0 < (Count.inner (exp F.t) R:ℝ) := by exact_mod_cast hn
    rw [log_le_iff_le_exp hn',exp_add,mul_comm (exp F.t)]
    linarith only [hb,hn',mul_le_mul_of_nonneg_right hd (exp_pos F.t).le]
  exact ⟨hT.trans ht,fun y hy => hY _ ⟨ht.trans hy.1,hy.2.trans hu⟩⟩

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
