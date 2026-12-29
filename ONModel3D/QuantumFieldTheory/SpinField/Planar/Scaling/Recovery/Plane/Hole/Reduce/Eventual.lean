module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Thin
import Mathlib.Tactic.Linarith

/-! Eventual size conditions for the outer frame, the seam width and
the reciprocal physical spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce

open Critical Filter Set
open scoped Topology

theorem eventually_frame (u v : ℂ) (δ : ℝ) : ∀ᶠ M : ℝ in atTop,
    0 ≤ M ∧ -(M-1) < u.im-δ ∧ v.im+δ < M-1 ∧
      ∀ d, -M ≤ Rectangle.coord u d - δ ∧ Rectangle.coord v d + δ ≤ M := by
  have hrect : ∀ᶠ M : ℝ in atTop,
      ∀ d, -M ≤ Rectangle.coord u d - δ ∧ Rectangle.coord v d + δ ≤ M := by
    refine eventually_all.mpr fun d => ?_
    filter_upwards [eventually_ge_atTop (δ-Rectangle.coord u d),
      eventually_ge_atTop (Rectangle.coord v d+δ)] with M hu hv
    exact ⟨by linarith only [hu],hv⟩
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_gt_atTop (δ-u.im+1),
    eventually_gt_atTop (v.im+δ+1), hrect] with M hM hu hv hc
  exact ⟨hM,by linarith only [hu],by linarith only [hv],hc⟩

theorem eventually_width {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w ∧ w ≤ δ ∧ w ≤ 1 := by
  have ht : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  filter_upwards [hp, ht.eventually_le_const hδ, ht.eventually_le_const zero_lt_one] with w h₀ h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

theorem inverse_tendsto {a : ℕ → Spacing} (ha : Vanishing a) :
    Tendsto (fun i => (a i).val⁻¹) atTop atTop :=
  Recovery.Plane.Seam.inverse_mesh ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
