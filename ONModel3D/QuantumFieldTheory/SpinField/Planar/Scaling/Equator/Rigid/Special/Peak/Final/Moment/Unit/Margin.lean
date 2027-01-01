module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Retain the prediction corridor on a larger comparison hole after rescaling. -/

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

theorem primitive_more (p : Primitive F.ν F.V (exp F.t) M x C q a F.A)
    (hC : 0 ≤ C) (ha : a ≤ b) :
    Primitive F.ν F.V (exp F.t) M x C q b F.A := by
  refine ⟨p.scalar,p.reading,fun r hr => (p.price r hr).trans ?_,p.residual⟩
  have hp := (exp_pos _).trans_le hr.1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hC) (by positivity)) (by positivity)

structure Margin (F : Frame) (g : Primitive.Control) (M a q p l u B : ℝ) : Prop where
  scaled : |log B| ≤ g.c*M/8
  positive : 0 < B
  first : l ≤ B
  next : l ≤ u
  last : u ≤ 1
  time : 0 ≤ F.t+log B
  inner : exp (-(g.c*(M/2)/8)) ≤ u/B
  signal : exp (-(g.c*(M/2)/8)) ≤ a
  room : 128 ≤ u * exp F.t
  fine : 8 * (u/B) ≤ 1
  smooth : B*l^2 ≤ u^2
  noise : exp (-(g.c*(M/2))) ≤ u/B/64
  power : q ∈ Icc 0 p
  slow : q ≤ 1

namespace Margin

variable (w : Margin F g M a q p l u B)
include w

theorem ready {P : Pricing F.ν D} (h : F.Ready P l) :
    (frame F B).Ready P (u/B) := by
  have he := w.positive
  refine ⟨w.time,div_pos h.smooth he,?_,?_,w.fine⟩
  · rw [Unit.time he]
    change (P.size:ℝ) ≤ F.ρ/B*(exp F.t*B)
    exact h.fine.trans_eq (by field_simp)
  change P.U*(F.ρ/B) ≤ _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.room.trans w.next) he.le

theorem chain (T : Rate F.ν) (hm : 0 ≤ M)
    (ha : Primitive (frame F B).ν (frame F B).V (exp (frame F B).t) (M/2) g.c
      g.cost q b (frame F B).A) (hb : 0 ≤ b) (ht : Polar F.V)
    (hv : ∀ i, Reading F.ν (l/64*exp F.t/2) (F.V i)) :
    (frame F B).Chain T g.cost b q (g.c*(M/2)) (u/B) 1 := by
  have he := w.positive
  refine chain_of_primitive (F := frame F B) T w.time ha g.cost_pos.le hb
    ⟨w.power.1,w.slow⟩ le_rfl ?_ (mul_nonneg g.rate.le (div_nonneg hm zero_le_two))
    w.noise (ht.smul _) ?_
  · rw [Unit.time he]
    exact w.room.trans_eq (by field_simp)
  intro i
  rw [Unit.time he]
  have hh : u/B/64*(exp F.t*B)/2 = u/64*exp F.t/2 := by field_simp
  rw [hh]
  exact ((hv i).mono (by linarith only [mul_le_mul_of_nonneg_right w.next (exp_pos F.t).le])).smul _

theorem length : |log B| ≤ M/4 := by
  have hh := w.scaled
  have he := g.rate
  have hM := nonneg_of_mul_nonneg_right
    (show 0 ≤ g.c*M by linarith only [hh,abs_nonneg (log B)]) he
  linarith only [hh,mul_le_mul_of_nonneg_right g.small hM,he,hM]

end Margin

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
