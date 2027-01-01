module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Last
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same small dose on every annulus exterior to the concentrated part of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


variable {U D p R E t n ε A : ℝ} {W : Source.Lattice.Window}

variable {L T₀ : ℝ}
variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K)

open Asymmetric (vacuum)
open Transport (Last Wall terminal power)
variable {i : Fin 3} {c : Point 2} {J : Site → ℝ}


structure Flat (F : Frame) {B : ℝ} {g : Primitive.Control} (S : Shell F.ν B g)
    (c : Point 2) (f : Point 2 → ℝ) (A R : ℝ) : Prop where
  positive : PositiveSource f B
  decay : Asymmetric.Decay S.σ A c f
  size : 1 ≤ A
  room : S.W ≤ R
  center : 10^4*R ≤ depth c
  large : 8^3*A ≤ R

variable (x₀ : Flat F S c f A R)

namespace Flat
include x₀

theorem one : 1 ≤ R := by linarith only [S.wide.2,x₀.room]

theorem dose : thin A R ∈ Ioc (0:ℝ) 1 ∧ thin A R*(8*R)^3 ≤ 1 :=
  small_dose x₀.one x₀.size x₀.large

theorem terrain {y : Point 2} (hy : ‖y‖ ≤ 8*R) :
    A * depth (y-c)^(-(17/4:ℝ)) ≤ thin A R :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (zero_lt_one.trans_le x₀.one)
    (far x₀.center x₀.one hy) (by norm_num)) (zero_le_one.trans x₀.size)

theorem size_at (y) (hy : ‖y‖ ≤ 8*R) :
    f y ≤ thin A R := (x₀.decay.size _).trans (x₀.terrain hy)

theorem smooth_at (j : Site) (hj : ‖F.position j‖ ≤ 8*R)
    (y) (hy : dist y (F.position j) ≤ 1) :
    |f y - f (F.position j)| ≤ thin A R * dist y (F.position j)^S.σ :=
  (x₀.decay.smooth y _ hy).trans (mul_le_mul_of_nonneg_right (x₀.terrain hj)
    (rpow_nonneg dist_nonneg _))

theorem local_field (p : Fee.Stage F S W M a q p D l b U ε) :
    Transport.Local F S.P f l R (thin A R) U := by
  refine ⟨p.fixed.ready,p.cap,p.control,p.unit,x₀.positive,x₀.one,x₀.dose.1,x₀.dose.2,?_,
    fun y hy => x₀.size_at y (by linarith only [hy,x₀.one])⟩
  have hi (y : Point 2) (hy : dist y (F.position 0) ≤ 4) := x₀.size_at y
    (by rw [position_zero,dist_zero_right] at hy; linarith only [hy,x₀.one])
  obtain ⟨j,hj,-⟩ := trial p.cap x₀.positive x₀.dose.1 hi (x₀.smooth_at 0
    (by rw [position_zero,norm_zero]; linarith only [x₀.one])) p.opening.small
  exact ⟨j,hj⟩

theorem inner (hr : 0 < r) (hd : S.W*r ≤ R) (hH : 1 ≤ H)
    (hm : ∀ j : Site, ‖F.position j‖ ≤ 2*R → |F.correction 1 j ω| ≤ H*a) :
    Range F S f ω a (thin A R) H r := by
  have hp : r ≤ R := by
    linarith only [mul_le_mul_of_nonneg_right S.wide.2 hr.le,hr,hd]
  have hv : outer S r ≤ 8*R := by
    unfold outer
    rcases le_total r 1 with h₀|h₀
    · rw [max_eq_left h₀]; linarith only [x₀.room]
    rw [max_eq_right h₀]; linarith only [hd]
  have hi : 0 ≤ outer S r := by linarith only [(bound_outer S r).1,le_max_left 1 r]
  exact ⟨x₀.positive,x₀.dose.1,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi hv 3)
    x₀.dose.1.1.le).trans x₀.dose.2,hH,fun y hy => x₀.size_at y (hy.trans hv),
    fun j hj => x₀.smooth_at j (by linarith only [hj,hp,hr]),
    fun j hj => hm _ (by linarith only [hj,hp])⟩

end Flat
end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
