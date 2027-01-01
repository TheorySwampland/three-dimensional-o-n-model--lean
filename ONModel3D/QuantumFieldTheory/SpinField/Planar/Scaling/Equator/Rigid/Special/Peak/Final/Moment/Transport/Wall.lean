module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Even
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common shell clocks and the conversion from integer prediction walls to radii. -/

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

structure Wall (F : Frame) {B : ℝ} {g : Primitive.Control} (S : Shell F.ν B g) (r R : ℝ) : Prop where
  room : 128 ≤ r*exp F.t
  order : S.W*r ≤ R
  start : S.E.N ≤ Count.inner (exp F.t) r
  scalar : IsScalarProbe F.A
  cubic : Scalar F.A
  support : DependsOn F.A (box (Count.inner (exp F.t) r) : Set Site)
  access : ∃ (Y : ℝ → FieldLaw 2) (O : Set (FieldLaw 2)) (T : ℝ),
    Primitive.Access g F.ν Y O T ∧
      T ≤ log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)) ∧
      ∀ u ∈ Icc (log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)))
          (log (Count.inner (exp F.t) R)), Y u ∈ O

def power {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) := 2+3*S.η

def terminal (F : Frame) {B : ℝ} {g : Primitive.Control} (S : Shell F.ν B g) (r R : ℝ) :=
  (8192*r/R)^(power S) * (prediction F.A (Count.inner (exp F.t) r))^2

namespace Wall

variable (h : Wall F S r R)
include h

theorem positive : 0 < r :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h.room) (exp_pos _).le

theorem width : 8192 * 2 * r ≤ S.W*r :=
  mul_le_mul_of_nonneg_right S.wide.2 h.positive.le

theorem grow : r ≤ S.W*r := by linarith only [h.width,h.positive]

theorem mesh : 5 ≤ Count.inner (exp F.t) (S.W*r) := by
  have hm : 2*(4096*Count.inner (exp F.t) r) ≤ Count.inner (exp F.t) (S.W*r) :=
    wall_room h.room (by decide : 1 ≤ (2:ℕ)) (by simpa using h.width)
  have he := (Count.inner_bounds h.room).1
  omega

theorem last_pos : 0 < R := h.positive.trans_le (h.grow.trans h.order)

theorem terminal_nonneg : 0 ≤ terminal F S r R := by
  have hr := h.positive
  have hd := h.last_pos
  unfold terminal
  positivity

theorem ratio (hu : u ∈ Icc (S.W*r) R) (hp : 0 ≤ s₀) (hs : s₀ ≤ s) :
    let n := 4096*Count.inner (exp F.t) r
    let m := Count.inner (exp F.t) u
    ((n:ℝ)/m)^s ≤ (8192*r/R)^s₀*(R/u)^s₀ := by
  intro n m
  have hr := h.positive
  have hu' := h.grow.trans hu.1
  have hd := h.last_pos
  have hv := hr.trans_le hu'
  have hx : 8192*r/u ≤ 1 := (div_le_one hv).mpr (by linarith only [hr,h.width,hu.1])
  refine (rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)/m) (wall_ratio h.room hu').2
    (hp.trans hs)).trans ((rpow_le_rpow_of_exponent_ge (by positivity) hx hs).trans_eq ?_)
  rw [← mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

end Wall

theorem power_mem {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) :
    power S ∈ Ico (0:ℝ) (9/4) := by
  unfold power
  constructor <;> linarith only [S.small.1,S.small.2]

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
