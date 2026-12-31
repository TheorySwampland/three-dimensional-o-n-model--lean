module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Definition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common numerical range for both spherical radii and the radial variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def Small (a : ℝ) := a ∈ Ioc (0:ℝ) (1/10000)

def Band (u : ℝ) := u ∈ Icc (48/100:ℝ) (53/100)

theorem band (hr : r ∈ widths) : Band r :=
  ⟨by linarith only [hr.1],by linarith only [hr.2]⟩

theorem shifted (hr : r ∈ widths) (hd : |d| ≤ delta) : Band (r+d) := by
  unfold delta at hd
  constructor <;> linarith only [hr.1,hr.2,abs_le.mp hd]

theorem Band.sin_range (h : Band u) : sin u ∈ Icc (45/100) (53/100) := by
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) h.1
  exact ⟨by linarith only [sin_ge_sub_cube hp.le,h.1,pow_le_pow_left₀ hp.le h.2 3],
    (sin_le hp.le).trans h.2⟩

theorem Band.cos_range (h : Band u) : cos u ∈ Icc (85/100) (90/100) := by
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) h.1
  constructor
  · linarith only [one_sub_sq_div_two_le_cos (x := u),pow_le_pow_left₀ hp.le h.2 2]
  by_contra! hn
  linarith only [sin_sq_add_cos_sq u,pow_le_pow_left₀ (by norm_num) hn.le 2,
    pow_le_pow_left₀ (by norm_num) h.sin_range.1 2]

theorem Small.squared (ha : Small a) : a^2 ≤ 1/100000000 :=
  (pow_le_pow_left₀ ha.1.le ha.2 2).trans_eq (by norm_num)

theorem Small.level_sq (ha : Small a) : level a ^ 2 = 1-a^2 :=
  Real.sq_sqrt (by linarith only [ha.squared])

theorem Small.level_bounds (ha : Small a) : level a ∈ Icc (999/1000) 1 := by
  have hp : 0 ≤ level a := sqrt_nonneg _
  constructor <;> nlinarith only [hp,ha.level_sq,ha.squared,sq_nonneg a]

theorem Small.depth_sq (ha : Small a) (hu : Band u) : depth a u ^ 2 = sin u ^ 2-a^2 :=
  Real.sq_sqrt (by linarith only [ha.squared,pow_le_pow_left₀ (by norm_num) hu.sin_range.1 2])

theorem Small.depth_bounds (ha : Small a) (hu : Band u) :
    depth a u ∈ Icc (44/100) (sin u) := by
  have hp : 0 ≤ depth a u := sqrt_nonneg _
  have h₁ := pow_le_pow_left₀ (by norm_num) hu.sin_range.1 2
  constructor
  · nlinarith only [hp,ha.depth_sq hu,ha.squared,h₁]
  exact (sq_le_sq₀ hp (by linarith only [hu.sin_range.1])).mp
    (by linarith only [ha.depth_sq hu,sq_nonneg a])

theorem Small.slope_bounds (ha : Small a) (hu : Band u) :
    slope a u ∈ Icc 1 3 := by
  have hd := ha.depth_bounds hu
  have hp : 0 < depth a u := lt_of_lt_of_le (by norm_num) hd.1
  rw [slope,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hd.1,hd.2,hu.sin_range.2,hu.cos_range.1,hu.cos_range.2]

def loss (a u : ℝ) := sin u - depth a u

theorem Small.loss_bounds (ha : Small a) (hu : Band u) :
    loss a u ∈ Icc 0 (2*a^2) := by
  have he : loss a u * (sin u + depth a u) = a^2 := by
    unfold loss
    linarith only [ha.depth_sq hu]
  have hl := sub_nonneg.mpr (ha.depth_bounds hu).2
  refine ⟨hl,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_left
    (show 1/2 ≤ sin u + depth a u by linarith only [hu.sin_range.1,(ha.depth_bounds hu).1])
    (show 0 ≤ loss a u from hl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
