module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Shade.Pull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for the deleted source and its angular remainder. The
second keeps a full factor of the angular width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Shade

open Critical MeasureTheory Real Set Metric
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped ENNReal

variable {Δ A δ t : ℝ} {F : Point 2 → ℝ} {z : Point 2}

open Disk (turn factor pole circle_pos)
open Cylinder (omitBall)
open Planar.Recovery.Plane (past halfSpace recordSpace)
open Critical.Interaction (Scales)
open scoped ContDiff

variable {Q : FieldLaw 2} {c σ L e : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y U V : Lp ℝ 2 Q.toMeasure}

open Cylinder (scale energy_le)

def small (F : Point 2 → ℝ) (z : Point 2) (δ : ℝ) (x : Point 2) :=
  F x * (1-omitBall z δ x)

structure Bounds (Δ A L σ δ e : ℝ) (z : Point 2) : Prop where
  pos : 0 < δ
  onPlane : z 0 = 0
  top : z 2 + δ ≤ L
  full : A*scale Δ*δ^(2-Δ)*δ < e^2*σ
  strip : A*scale Δ*δ^(2-Δ)*(2*L) < e*σ

theorem Bounds.support (a : Bounds Δ A L σ δ e z) {x : Point 2} (hx : small F z δ x ≠ 0) :
    radius (x-z) ≤ δ ∧ x 0 ≤ δ ∧ x 2 ≤ L := by
  have hr : radius (x-z) ≤ δ := by
    by_contra! hh
    apply hx
    rw [small,Cylinder.one a.pos hh.le,sub_self,mul_zero]
  have hs (i : Fin 3) : x i - z i ≤ δ := by
    have ht := (norm_le_pi_norm (x-z) i).trans ((Collision.norm_le_radius _).trans hr)
    rw [Pi.sub_apply,Real.norm_eq_abs] at ht
    exact (le_abs_self _).trans ht
  exact ⟨hr,by simpa only [a.onPlane,sub_zero] using hs 0,by linarith only [hs 2,a.top]⟩

theorem Bounds.full_lt (a : Bounds Δ A L σ δ e z) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (h : Upper (3-Δ) A F) (hA : 0 ≤ A) :
    energy Δ (future.indicator (small F z δ)) < (e^2*σ)^2 := by
  have hd := a.pos
  have hs : 0 ≤ scale Δ := sqrt_nonneg _
  refine (energy_le hΔ hA hd.le hd a.onPlane (Cylinder.removed h z δ) (fun _ _ hx =>
    ⟨(a.support (F := F) hx).1,(a.support (F := F) hx).2.1⟩)).trans_lt ?_
  exact pow_lt_pow_left₀ a.full (by positivity) (by decide)

theorem Bounds.strip_lt (a : Bounds Δ A L σ δ e z) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (h : Upper (3-Δ) A F) (hA : 0 ≤ A) (hL : 0 < L) (ht : 0 < t) :
    energy Δ (future.indicator (deleted L t (small F z δ))) < (e*t*σ)^2 := by
  have hd := a.pos
  have hs : 0 ≤ scale Δ := sqrt_nonneg _
  refine (energy_le hΔ hA (mul_pos ht (mul_pos two_pos hL)).le hd a.onPlane
    (upper hL (Cylinder.removed h z δ) t) ?_).trans_lt ?_
  · intro x hx hy
    have hz := a.support (F := F) (left_ne_zero_of_mul hy)
    exact ⟨hz.1,thin hL ht hx hz.2.2 hy⟩
  refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
  linarith only [mul_lt_mul_of_pos_right a.strip ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Shade
