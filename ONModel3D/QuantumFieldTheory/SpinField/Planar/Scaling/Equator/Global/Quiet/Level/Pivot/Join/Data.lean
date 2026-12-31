module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two true shoulders meeting at a common point. They may be
tangent with ordered curvatures or transverse with equal curvature.
Only the observation height, not the larger frame radius, enters
the angular displacement of the two pivots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join

open Set Metric Real Biarc
open Tent (chip outer)
open scoped RealInnerProductSpace

structure Data (f k : Frame) (a b h L : ℝ) : Prop where
  base : f.base = north
  same : k.base = f.base
  normal : f.normal = triple 0 1 0
  hand : k.hand = f.hand
  tilt : ‖k.normal-f.normal‖ ≤ h
  roof : |a| ∈ Icc (1/2:ℝ) 10
  floor : |b| ∈ Icc (1/2:ℝ) 10
  shape : (k = f ∧ b ≤ a) ∨ (a = b ∧ 0 < ⟪k.normal,f.tangent⟫)
  size : L ∈ Ioc (0:ℝ) (1/10^80)
  height : h ∈ Icc (L^2) (L/10^10)

def right (f : Frame) := Support.tilted f (-20) (1/10^25) 0

def patch (f k : Frame) (a b L : ℝ) : Patch :=
  ⟨Support.based f b,Support.based k a,Tent.left f 0 L,right f⟩

def turn (h L : ℝ) := 10^8*h^2/L

structure View (f k : Frame) (a b h : ℝ) (Y : Set Space) : Prop where
  near : ∀ y ∈ Y, ‖y-f.base‖ ≤ h
  floor : ∀ y ∈ Y, |f.score b y| ≤ h^2
  roof : ∀ y ∈ Y, |k.score a y| ≤ h^2

structure Stations (f k : Frame) (a b h L : ℝ) (Y : Set Space) (i j : Frame) : Prop where
  relay : Relay i j L (4*outer) (chip L)
  first : Station (patch f k a b L) i Y L (turn h L) (chip L) (h^2) a
  last : Station (patch f k a b L) j Y (4*outer) (turn h L) (chip L) (h^2) b
  upright : (patch f k a b L).Upright
  inner : i.disk L ⊆ f.disk (2*L)
  outer : f.disk (2*L) ⊆ ball 0 Tent.outer
  pole : ‖j.base-north‖ ≤ Tent.outer
  within : stereo ⁻¹' Y ⊆ f.disk (2*L)

variable {f k : Frame} {a b h L : ℝ} {Y : Set Space}

theorem right_score (f : Frame) (y : Space) :
    (right f).score y = f.score (-20) y-⟪f.tangent,y⟫/10^25 := by
  simp only [right,Support.tilted,Support.score,Frame.score,inner_add_left,real_inner_smul_left]
  ring

namespace Data

variable (g : Data f k a b h L)
include g

theorem pos : 0 < h := (sq_pos_of_pos g.size.1).trans_le g.height.1

theorem tiny : h ≤ 1/10^80 := by linarith only [g.height.2,g.size.2]

theorem roof_bound : |a| ≤ 11 := g.roof.2.trans (by norm_num)
theorem floor_bound : |b| ≤ 11 := g.floor.2.trans (by norm_num)

theorem curved : a ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le g.roof.1)
theorem curved' : b ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le g.floor.1)

theorem tangent : ‖k.tangent-f.tangent‖ ≤ h := by
  have hh : |f.hand| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,f.hh,one_pow]
  rw [Frame.tangent,Frame.tangent,g.hand,g.same,← smul_sub,norm_smul,Real.norm_eq_abs,hh,
    one_mul,skew_sub]
  refine (norm_add_le ..).trans ((add_le_add (norm_skew_le ..) (norm_skew_le ..)).trans ?_)
  rw [sub_self,norm_zero,f.norm_base]
  linarith only [g.tilt]

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join
end
