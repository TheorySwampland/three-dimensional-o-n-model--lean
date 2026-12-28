module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Adjustment.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smooth.Dominated
import Mathlib.Analysis.Calculus.MeanValue

/-! The increment of the positive corner correction is controlled by
the one-arm window bound. Its derivative along the moving aperture
is never taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- This is precisely the correction field required by the finite
increment comparison. The raw correction can be discontinuous. -/
theorem Adjustment.expense {J : ℝ → ℝ → ℝ} {E φ : ℝ → ℝ} {p c z : ℝ}
    (h : Adjustment J E z) (hp : 0 < p) (hc : 0 ≤ c) (he : WindowCost E)
    (ht : Time φ) (hd : ContDiff ℝ 1 φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t x : ℝ, x ≤ z → ∀ᶠ u in 𝓝[>] (0 : ℝ),
      Adjustment.smear J p φ (path t x c u) - Adjustment.smear J p φ (t, x) ≤
        u * D * Real.exp x ^ (2 / 3 : ℝ) := by
  obtain ⟨L, hL, C, hC, hb, hs⟩ := Smooth.radii ht hd
  refine h.cost hp hc he ht hL (fun s hh => (hs s hh).1) hC (fun s => (hb s).1) ?_
  intro s r
  have h₁ : ∀ u ∈ (univ : Set ℝ), DifferentiableAt ℝ φ u :=
    fun u _ => hd.differentiable one_ne_zero u
  have h₂ : ∀ u ∈ (univ : Set ℝ), ‖deriv φ u‖ ≤ C :=
    fun u _ => (Real.norm_eq_abs _).trans_le (hb u).2
  have hm := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    h₁ h₂ (mem_univ r) (mem_univ s)
  simpa only [Real.norm_eq_abs] using hm

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
