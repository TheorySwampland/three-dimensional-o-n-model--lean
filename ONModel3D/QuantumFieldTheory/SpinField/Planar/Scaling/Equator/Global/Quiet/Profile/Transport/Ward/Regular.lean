module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A family of test sources for the two Ward variations. The
space and first derivative bounds are allowed to grow together.
Only the amplitude of the nonnegative background is kept fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}


structure Regular (B D M : ℝ) (f ω : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  optical : ContDiff ℝ 1 ω
  range : ∀ x, f x ∈ Icc (0:ℝ) B
  support : ∀ x, D ≤ ‖x‖ → f x = 0
  slope : ∀ x y, |f x - f y| ≤ D*dist x y
  shift : ∀ x y, |ω x - ω y| ≤ D*dist x y
  length : ∀ x, ‖x‖ ≤ D+2 → |ω x| ≤ M/2

theorem Regular.compact (h : Regular B D M f ω) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Point 2) D) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun he => hx (h.support x he.le)

theorem Regular.source (h : Regular B D M f ω) : PositiveSource f B :=
  ⟨⟨h.smooth.continuous.integrable_of_hasCompactSupport h.compact,h.compact⟩,h.range⟩

structure Estimate (F : Frame) (w : Rigid.Special.Source.Lattice.Window) (B D M e : ℝ) : Prop where
  plain : ∀ f ω, Regular B D M f ω → ∀ o : Point 2, ‖o‖ ≤ D →
    |scalar F (dilation o) f ω - total F w.u w.L f ω| ≤ e
  center : ∀ f ω, Regular B D M f ω → ∀ i : Fin 3,
    |marked F w.u i f ω - 2 * F.moment w.u w.v w.a w.L f ω i| ≤ e

theorem Regular.mono (h : Regular B D M f ω) (hD : D ≤ H)
    (hω : ∀ x, ‖x‖ ≤ H+2 → |ω x| ≤ M/2) :
    Regular B H M f ω :=
  ⟨h.smooth,h.optical,h.range,fun _ hx => h.support _ (hD.trans hx),
    fun x y => (h.slope x y).trans (mul_le_mul_of_nonneg_right hD dist_nonneg),
    fun x y => (h.shift x y).trans (mul_le_mul_of_nonneg_right hD dist_nonneg),hω⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
