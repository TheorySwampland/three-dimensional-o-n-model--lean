module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Marker
import Mathlib.Tactic.Linarith

/-! Two supporting circles with a short interval of common boundary between opposite changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C h U : ℝ} {z : ℂ} {X Y : ℝ → Set ℂ}

open Bow.Fan (reach side direction)
open scoped RealInnerProductSpace

def ordinate (g : Chart) (r : ℝ) (z : ℂ) := ⟪normal g r,z - g.center r⟫

def level (g : Chart) (r : ℝ) (z : ℂ) := dist z (g.center r)^2 - g.radius r^2

def shifted (g : Chart) (r b U : ℝ) :=
  ball (axis g r b) (√(g.radius r^2 + b^2 + 2*b*U))

def last (g : Chart) (r b U : ℝ) :=
  K g r b ∪ (g.disk r ∩ shifted g r b U)

def first (g : Chart) (r b U : ℝ) :=
  K g r (-b) ∩ last g r b U

def probe (g : Chart) (r b U : ℝ) :=
  shifted g r (-b) U \ closure (last g r b U)

theorem mem_shifted (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r) :
    z ∈ shifted g r b U ↔ level g r z < 2*b*(ordinate g r z + U) := by
  rw [shifted,mem_ball,Real.lt_sqrt (dist_nonneg),axis,dist_eq_norm,← sub_sub,
    norm_sub_sq_real,real_inner_smul_right,real_inner_comm,norm_smul,
    normal_unit hp he,mul_one,Real.norm_eq_abs,sq_abs,level,ordinate,dist_eq_norm]
  constructor <;> intro h <;> linarith only [h]

theorem mem_K (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r) :
    z ∈ K g r b ↔ level g r z < 2*b*ordinate g r z := by
  simpa only [shifted,add_zero,mul_zero,K,size] using
    (mem_shifted (z := z) (b := b) (U := 0) hp he)

theorem mem_disk (hp : 0 < g.radius r) :
    z ∈ g.disk r ↔ level g r z < 0 := by
  rw [Chart.disk,mem_ball,level,sub_lt_zero,sq_lt_sq₀ dist_nonneg hp.le]

theorem mem_last (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r) :
    z ∈ last g r b U ↔ level g r z <
      max (2*b*ordinate g r z) (min 0 (2*b*(ordinate g r z+U))) := by
  rw [last,mem_union,mem_inter_iff,mem_K hp he,mem_disk hp,mem_shifted hp he,
    lt_max_iff,lt_min_iff]

theorem first_inside (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r) :
    first g r b U ⊆ g.disk r := by
  rintro z ⟨h₁,h₂|h₂⟩
  · rw [mem_K hp he] at h₁ h₂
    rw [mem_disk hp]
    linarith only [h₁,h₂]
  exact h₂.1

theorem last_open (g : Chart) (r b U : ℝ) : IsOpen (last g r b U) :=
  isOpen_ball.union (isOpen_ball.inter isOpen_ball)

theorem first_open (g : Chart) (r b U : ℝ) : IsOpen (first g r b U) :=
  isOpen_ball.inter (last_open _ _ _ _)

theorem probe_open (g : Chart) (r b U : ℝ) : IsOpen (probe g r b U) :=
  isOpen_ball.sdiff isClosed_closure

theorem last_bounded (g : Chart) (r b U : ℝ) : Bornology.IsBounded (last g r b U) :=
  isBounded_ball.union (isBounded_ball.subset inter_subset_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
