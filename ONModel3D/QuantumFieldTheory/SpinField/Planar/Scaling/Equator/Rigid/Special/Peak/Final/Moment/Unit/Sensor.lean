module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Window
import Mathlib.Tactic.Linarith

/-! A smaller auxiliary mesh tests the same scalar chain and count. Restore the physical sensor only after changing units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Selection.Speed (spacing)
open scoped Topology

namespace Unit

variable {F : Frame} {B : ℝ}


open Equator.Quiet.Profile.Insertion (Rate dyadicCost dyadicCost_ge)
open Rigid.Special.WallFilter (Reading Polar)

variable {C a p q M u l v b x : ℝ} {T : Rate F.ν}


open Equator.Quiet.Profile.Insertion (Pricing)
open Equator.Quiet.Profile.Insertion.Frame (Shell chain_of_primitive)

variable {g : Primitive.Control} {D L : ℝ} {S : Shell F.ν D g}


def sensor (F : Frame) (ρ : ℝ) := {F with ρ := ρ}

variable {ρ : ℝ}

theorem new_ready (h : F.Ready S.P l) (hlo : F.ρ ≤ ρ) (hhi : S.P.U*ρ ≤ l) :
    (sensor F ρ).Ready S.P l :=
  ⟨h.time,h.smooth.trans_le hlo,h.fine.trans (mul_le_mul_of_nonneg_right hlo (exp_pos _).le),
    hhi,h.small⟩

theorem new_chain (h : F.Chain T C a q x l 1) (ρ : ℝ) :
    (sensor F ρ).Chain T C a q x l 1 := by
  intro u hu v hv
  have hh := h u hu v hv
  exact ⟨hh.time,hh.cost,hh.size,hh.power,hh.adjacent,hh.prepared,hh.difference,hh.fixed⟩

theorem new_window (h : F.PairWindow S M a q l C p L) (hlo : F.ρ ≤ ρ)
    (hhi : S.P.U*ρ ≤ l) (hf : ρ ≤ l^2) :
    (sensor F ρ).PairWindow S M a q l C p L :=
  ⟨new_ready (S := S) h.ready hlo hhi,new_chain h.chain _,h.slow,h.time,h.signal,h.inner,
    hf,h.large,h.start,h.scalar,h.initial,h.count⟩

structure Primary (F : Frame) {D : ℝ} {g : Primitive.Control}
    (S : Shell F.ν D g) (M a q p l C L : ℝ) : Prop where
  pair : (sensor F (l^2)).PairWindow S M a q l C p L
  positive : 0 < l
  cost : 0 < C
  primitive : Primitive F.ν F.V (exp F.t) M g.c g.cost q a F.A
  polar : Polar F.V
  reading : ∀ i, Reading F.ν (l/64*exp F.t/2) (F.V i)
  actual : l^2 ≤ F.ρ

def total (a B p : ℝ) := a * stretch B (2*p)

theorem primary_window (h : Primary F S M a q p l C L)
    (w : Margin F g M a q p l u B) (hp : 0 < p)
    (hr : S.P.U*F.ρ ≤ u) (hs : B*F.ρ = u^2) :
    (frame F B).PairWindow S (M/2) (total a B p) q (u/B)
      (C + budget S.T g.cost p) p L := by
  have hb := w.positive
  have w' : Margin (sensor F (l^2)) g M a q p l u B :=
    ⟨w.scaled,hb,w.first,w.next,w.last,w.time,w.inner,w.signal,w.room,w.fine,w.smooth,
      w.noise,w.power,w.slow⟩
  have he := pair_window w' h.pair hp h.cost h.primitive h.polar h.reading
  have hlo : (frame (sensor F (l^2)) B).ρ ≤ F.ρ/B :=
    div_le_div_of_nonneg_right h.actual hb.le
  have hhi : S.P.U*(F.ρ/B) ≤ u/B := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hr hb.le
  have hf : F.ρ/B = (u/B)^2 := by
    rw [div_pow,div_eq_div_iff hb.ne' (sq_pos_of_pos hb).ne']
    linarith only [congrArg (· * B) hs]
  exact new_window he hlo hhi hf.le

theorem primary_primitive (h : Primary F S M a q p l C L)
    (w : Margin F g M a q p l u B) (hp : 0 < p) :
    Primitive (frame F B).ν (frame F B).V (exp (frame F B).t)
      (M/2) g.c g.cost q (total a B p) (frame F B).A := by
  have ha := (exp_pos _).trans_le h.pair.signal
  have hh := primitive w.positive w.scaled ha.le g.cost_pos.le h.primitive
  exact primitive_more (F := frame F B) hh g.cost_pos.le (mul_le_mul_of_nonneg_left
    ((distortion_le w.positive w.power).trans (stretch_double B hp.le)) ha.le)

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
