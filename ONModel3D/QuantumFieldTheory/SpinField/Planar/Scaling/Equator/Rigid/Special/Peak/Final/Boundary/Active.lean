module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the original cutoff to locate the moving test. All
bounds are in the absolute coordinates of this lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

structure Active (p : Band.Chart) (E h : ℝ) (x : Point 2) : Prop where
  price : p.Price E
  gate : Source.Cap.window p.n (atPoint p.s x) ≠ 0
  width : h ∈ Ioc (0:ℝ) (1/100)
  gap : h ≤ exp (-p.n)

namespace Active

variable (g : Active p E h x)
include g

theorem pole : h ≤ ‖atPoint p.s x‖ :=
  (Source.Lattice.active_gap (zero_le_one.trans p.deep) g.gap g.gate).le

theorem moving_active : p.active (moving p.t p.s x p.u) := by
  rw [Band.Chart.active,Band.Chart.x,original_moving p.t p.pos.le p.path]
  exact g.gate

theorem domain : p.domain (moving p.t p.s x p.u) :=
  p.nearby g.moving_active (by simp)

theorem center : ‖moving p.t p.s x p.u‖ ≤ E :=
  (p.band g.moving_active).2.trans (by linarith only [g.price.room,sq_nonneg p.R])

theorem units :
    breadth p.t p.s x p.u ≤ E ∧ (breadth p.t p.s x p.u)⁻¹ ≤ E := by
  have ha := g.price.width.value _ g.domain
  have hb := g.price.inverse.value _ g.domain
  simp only [Band.Chart.breadth,Spatial.width,original_moving p.t p.pos.le p.path] at ha hb
  exact ⟨(le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans ha),
    (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans hb)⟩

theorem at_source : Optics.At E p.s (Spatial.time p.t p.s x p.u)
    (Spatial.center p.t p.s x p.u) := by
  have ha := g.price.at_point g.domain
  rwa [Band.Chart.clock,Band.Chart.position,Band.Chart.x,original_moving p.t p.pos.le p.path] at ha

theorem sensor (y : Point 2) :
    Source.Lattice.direction p.t p.s h x p.u y =
      h⁻¹^3 * localKernel (skew (atPoint p.s x) p.u h)
        ((h*breadth p.t p.s x p.u)⁻¹ • (y-moving p.t p.s x p.u)) := by
  have hb := breadth_pos p.t p.pos x p.path.1
  have he := centered_sensor p.t p.pos p.path g.width g.pole y
  rw [probeFactor_eq,mul_inv,mul_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero 3 (inv_pos.mpr hb).ne') (he.trans (by ring))

end Active

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
