module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common collection of disjoint auxiliary walls in all free
testing volumes and in the whole lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open StatisticalMechanics QFTInfra.Foundation Critical
open Scaling.Equator.Window.Prediction (gap gap_cast move_inside)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)

variable {l u : ℕ} {p q : Point 2} {s : ℝ} {π : State} {o i : Site}

theorem separated (hr : 1 ≤ (width l:ℝ)*s)
    (h : 8*((u:ℝ)+1)*s ≤ dist p q) (x : Site) :
    2 * (u * radius l s) + 1 < gap (x + anchor l p) (x + anchor l q) := by
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [gap_cast,dist_comm,dist_add_left]
  push_cast
  have hd := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (width l) (α := ℝ))).trans
    (distance l p q)
  have ha := mul_le_mul_of_nonneg_left (radius_le hr) (Nat.cast_nonneg (α := ℝ) u)
  have hb := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) u)
  linarith only [hd,ha,hb,hr,Nat.cast_nonneg (α := ℝ) u]

theorem covered (hπ : Stair.Region π o l i) (hr : 1 ≤ (width l:ℝ)*s)
    (hu : 384*(u:ℝ)*s ≤ 1) (hp : ‖p‖ ≤ 1/4) :
    FreeExterior π (move (center o l i + anchor l p) (box (128*(u * radius l s)))) := by
  refine FreeExterior.mono hπ (move_inside ?_)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  rw [gap_cast,dist_eq_norm,add_sub_cancel_left]
  have ha := mul_le_mul_of_nonneg_left (radius_le hr) (Nat.cast_nonneg (α := ℝ) u)
  have hb := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (width l))
  linarith only [norm_anchor hp l,ha,hb,Nat.cast_nonneg (α := ℝ) (width l)]

structure Arrangement {J : Type} (u : ℕ) (p : J → Point 2) (s : ℝ) : Prop where
  positive : 0 < s
  small : s ≤ 1/8
  wall : 384*(u:ℝ)*s ≤ 1
  center : ∀ j, ‖p j‖ ≤ 1/4
  apart : ∀ j k, j ≠ k → 8*((u:ℝ)+1)*s ≤ dist (p j) (p k)

structure Supported (p : Point 2) (s : ℝ) (f : RealTest) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  support : ∀ x, f x ≠ 0 → dist x p ≤ s

theorem Supported.interior {f : RealTest} (h : Supported p s f)
    (hp : ‖p‖ ≤ 1/4) (hs : s ≤ 1/8) : Stair.Interior f := by
  intro x hx
  by_contra he
  have hh := dist_triangle x p 0
  rw [dist_zero_right,dist_zero_right] at hh
  linarith only [hx,h.support x he,hp,hs,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end
