module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Overlap
import Mathlib.Tactic

/-! Replacing both amplitudes by their direction kernels controls every rotated and translated affinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

theorem difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : ∀ v, ‖T v‖ = ‖v‖)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x,T x⟫_ℂ - ⟪y,T y⟫_ℂ‖ ≤ 2 * ‖x - y‖ := by
  have he : ⟪x,T x⟫_ℂ - ⟪y,T y⟫_ℂ = ⟪x-y,T x⟫_ℂ + ⟪y,T (x-y)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    abel
  rw [he]
  refine (norm_add_le_of_le (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans_eq ?_
  rw [hT, hT, hx, hy, one_mul, mul_one, two_mul]

theorem error (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (ρ : ℝ) (hR : 0 < R) (hL : Even L.val)
    (g : GroupO N) (y : Square L) :
    |Affinity.I β R g y - Laplace.overlap (Laplace.kappa ρ R L) (north N) (column g)| ≤
      2 * ‖Affinity.vector N L β R - vector N L β ρ R‖ := by
  have h := difference (Unitary.U (Facing.law N L β) β g y)
    (Unitary.U_norm _ _ _ _) _ _ (Affinity.norm_vector N hβ hL hR) (norm_vector hN L β ρ R)
  rw [Affinity.inner_eq, inner_overlap hN, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

theorem compare (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ) (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ L in Shape.widths, ∀ (g : GroupO N) (y : Square L),
      |Affinity.I β R g y - Laplace.overlap (Laplace.kappa ρ R L) (north N) (column g)| ≤
        2 * allowance N R + ε := by
  filter_upwards [Shape.even, bound hN hβ hρ hμ hi hA hR (half_pos he)] with L hL hu
  intro g y
  exact (error hN hβ ρ hR hL g y).trans (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
