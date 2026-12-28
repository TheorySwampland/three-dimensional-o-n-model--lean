module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Leg.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Oriented charts about the two nearby points of tangency -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s t : ℝ} {j : Side}

/-- A tangent foot at horizontal distance (32/5)s r from the pole. -/
structure Tilt (s : ℝ) where
  u : ℝ
  positive : 0 < s
  small : s ≤ 1/65536
  nonneg : 0 ≤ u
  unit : u^2 + (32/5*s)^2 = 1

namespace Tilt

def make (hs : 0 < s) (hu : s ≤ 1/65536) : Tilt s :=
  ⟨Real.sqrt (1 - (32/5*s)^2),hs,hu,Real.sqrt_nonneg _,by
    rw [Real.sq_sqrt (by nlinarith only [hs,hu] : 0 ≤ 1 - (32/5*s)^2)]
    ring⟩

variable (g : Tilt s)

theorem le_one : g.u ≤ 1 := by
  nlinarith only [g.unit,sq_nonneg (32/5*s)]

theorem near : 1 - 41*s^2 ≤ g.u := by
  nlinarith only [g.unit,sq_nonneg s,mul_le_of_le_one_right g.nonneg g.le_one]

def axis (j : Side) : Circle := ⟨⟨g.u,match j with
    | .east => -(32/5*s)
    | .west => 32/5*s⟩,by
  change Complex.mk g.u (match j with
    | .east => -(32/5*s)
    | .west => 32/5*s) ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  cases j <;> simp only <;> linarith only [g.unit]⟩

def chart (j : Side) (w : ℂ) := rotation (g.axis j) (Leg.view j w)

theorem horizontal (j : Side) (w : ℂ) :
    along j (g.chart j w) = 32/5*s*w.im - g.u*w.re := by
  rw [chart,rotation_apply]
  cases j <;> simp [axis,Leg.view,along]
  ring

theorem vertical (j : Side) (w : ℂ) :
    (g.chart j w).im = 32/5*s*w.re + g.u*w.im := by
  rw [chart,rotation_apply]
  cases j <;> simp [axis,Leg.view,along] <;> ring

theorem inv_horizontal (j : Side) (w : ℂ) :
    w.re = 32/5*s*(g.chart j w).im - g.u*along j (g.chart j w) := by
  rw [horizontal,vertical]
  linear_combination -w.re * g.unit

theorem inv_vertical (j : Side) (w : ℂ) :
    w.im = 32/5*s*along j (g.chart j w) + g.u*(g.chart j w).im := by
  rw [horizontal,vertical]
  linear_combination -w.im * g.unit

theorem norm (j : Side) (w : ℂ) : ‖g.chart j w‖ = ‖w‖ := by
  rw [chart,LinearIsometryEquiv.norm_map,Leg.view_norm]

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
