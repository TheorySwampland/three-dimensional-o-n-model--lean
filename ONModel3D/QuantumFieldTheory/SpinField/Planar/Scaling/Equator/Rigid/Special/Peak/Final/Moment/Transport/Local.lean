module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate the local small-scale power and the volume price without losing the dose. -/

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


structure Local (F : Frame) {B : ℝ} (P : Pricing F.ν B) (f : Point 2 → ℝ)
    (l R d L : ℝ) : Prop where
  ready : F.Ready P l
  height : 1 ≤ B
  large : Source.Tail.Band.Allow F.ν B L
  cost : 1 ≤ L
  source : PositiveSource f B
  range : 1 ≤ R
  size : d ∈ Ioc (0:ℝ) 1
  volume : d*(8*R)^3 ≤ 1
  trial : ∃ k, Dose F 0 f k B 1 d
  near : ∀ y, ‖y‖ ≤ 4*R → f y ≤ d

def allowance {ν : Construction.Mesh.Grid.Law} (P : Pricing ν B) (d R L : ℝ) :=
  (P.C + L)*d*(8*R)^(3/4:ℝ)

namespace Local

variable (h : Local F P f l R d L)
include h

theorem nonneg : 0 ≤ allowance P d R L := by
  have ha := P.field.positive
  have hb := h.size.1
  have hc := h.range
  have hd := h.cost
  unfold allowance
  positivity

theorem small_charge :
    d*P.C ≤ allowance P d R L := by
  have hr : 1 ≤ (8*R)^(3/4:ℝ) := one_le_rpow
    (by linarith only [h.range]) (by norm_num)
  have hc : P.C ≤ P.C+L := le_add_of_nonneg_right (zero_le_one.trans h.cost)
  unfold allowance
  rw [mul_comm d]
  refine (mul_le_mul_of_nonneg_right hc h.size.1.le).trans ?_
  exact le_mul_of_one_le_right (mul_nonneg (P.field.positive.le.trans hc) h.size.1.le) hr

theorem volume_charge (hv : 0 < v) (hv' : v ≤ R) :
    L*(d*(8*v)^3) ≤ allowance P d R L * expense (8*v) := by
  have hr := zero_lt_one.trans_le h.range
  have hd := h.size.1
  have hc := h.cost
  have he : (8*v)^3 = (8*v)^(3/4:ℝ)*(8*v)^(9/4:ℝ) := by
    rw [← rpow_add (by positivity),show (3:ℝ)/4 + 9/4 = (3:ℕ) by norm_num,rpow_natCast]
  rw [he,allowance,expense]
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left P.field.positive.le) hd.le)
    (rpow_le_rpow (by positivity) (by linarith only [hv']) (by norm_num))
    (by positivity) (by have := P.field.positive; positivity)) (by positivity)

theorem compact : F.ρ ∈ Ioc (0:ℝ) 1 := ⟨h.ready.smooth,
  by linarith only [h.ready.radius,h.ready.room,h.ready.small]⟩

end Local

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
