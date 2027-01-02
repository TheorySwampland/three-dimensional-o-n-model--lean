module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Island
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

/-! A fixed strict margin absorbs the rounding error of the center. The support estimate also works for any observable measurable in the local magnetic information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Planar.Recovery (location)
open Stress.Fixed
open scoped Classical Topology

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {b r R : Spacing} {x c : Point 2} {X : Field 2 → ℝ} {m : ℕ}

theorem relative_site (ha : Vanishing a) (x : Point 2) (h : r.val < R.val) :
    ∀ᶠ k in atTop, ∀ y : Site,
      Critical.Interaction.radius (location (a k) y - x) < r.val →
      -snap (a k) x + y ∈ box (extent (a k) R) := by
  have ht := (tendsto_iff_dist_tendsto_zero.mp (round_center ha x)).eventually_lt_const
    (sub_pos.mpr h)
  filter_upwards [ht] with k hk y hy
  rw [neg_add_eq_sub]
  apply mem_box_norm.mpr
  rw [← dist_eq_norm]
  apply (mul_le_mul_iff_right₀ (a k).property).mp
  rw [← lattice_dist]
  refine le_trans ?_ (extent_le _ _)
  have hh : dist (location (a k) y) x < r.val := by
    rw [dist_eq_norm]
    exact (Collision.norm_le_radius _).trans_lt hy
  rw [dist_comm] at hk
  exact (dist_triangle _ x _).trans (by linarith only [hh,hk])

theorem island_support (hS : IsRawField S) (z : Spacing → Spacing)
    (ha : Vanishing a) (hr : r.val < R.val)
    (hx : Measurable[Magnetic.info {w | Critical.Interaction.radius (w-x) < r.val}] X) :
    ∀ᶠ k in atTop, DependsOn (island S z (a k) x X) (box (extent (a k) R) : Set Site) := by
  filter_upwards [relative_site ha x hr] with k hk σ τ he
  apply Magnetic.local_lattice hS z (a k) hx
  exact fun y hy => he _ (hk y hy)

theorem island_local (hS : IsRawField S) (z : Spacing → Spacing)
    (ha : Vanishing a) (hr : r.val < R.val)
    (hx : Exterior.Cylinder {w | Critical.Interaction.radius (w-x) < r.val} X)
    (h : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ k in atTop, IsBoundedObservable (island S z (a k) x X) ∧
      DependsOn (island S z (a k) x X) (box (extent (a k) R) : Set Site) ∧
      ∀ σ, island S z (a k) x X σ ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [island_support hS z ha hr hx.measurable] with k hk
  exact ⟨island_bounded hS z _ _ hx.continuous.measurable h,hk,island_range h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
