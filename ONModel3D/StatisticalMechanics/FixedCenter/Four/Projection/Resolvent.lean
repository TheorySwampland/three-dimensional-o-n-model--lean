module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Square
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Trace

/-! Soft low-frequency projections at successive scales. Write Sₚ for the
inverse Laplacian of mass p². The difference Sₚ − S₄ₚ is dominated by
15 p² Sₚ², whose trace is controlled by the existing dispersion bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open MeasureTheory PhaseDiagram Five.Band
open scoped InnerProductSpace

variable {k : ℕ} {p : ℝ} {S T : Space k →ₗ[ℝ] Space k}

theorem norm_resolvent (hp : 0 < p) (hs : ∀ v, massive (p^2) (S v) = v) (v : Space k) :
    ‖S v‖ ^ 2 ≤ (p^2)⁻¹ ^ 2 * ‖v‖ ^ 2 := by
  have h := energy_lower (p^2) (S v)
  rw [hs] at h
  refine le_trans ((le_inv_mul_iff₀ (sq_pos_of_pos hp)).mpr
    (h.trans (resolvent_bounds (sq_pos_of_pos hp) hs v).2)) ?_
  rw [sq ((p^2)⁻¹), mul_assoc]

theorem shell (hs : ∀ v, massive (p^2) (S v) = v)
    (ht : ∀ v, massive ((4*p)^2) (T v) = v) (v : Space k) :
    ⟪v, S v⟫_ℝ ≤ 15*p^2*‖S v‖^2 + ⟪v, T v⟫_ℝ := by
  let m := (4*p)^2
  have h : 0 ≤ ⟪massive m (T v - S v), T v - S v⟫_ℝ :=
    le_trans (by unfold m; positivity) (energy_lower m _)
  have h₁ := energy_massive (p^2) (S v)
  rw [hs] at h₁
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, massive_symmetric m (S v) (T v),
    ht, real_inner_comm v (S v), energy_massive] at h
  unfold m at h
  linarith only [h,h₁]

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {Z : Ω → Space k} {P A t : ℝ}

theorem Envelope.resolvent (h : Envelope μ Z P A) (hZ : Continuous Z)
    (hA : 0 ≤ A) (hp : 0 < p) (hS : S.IsSymmetric) (hs : ∀ v, massive (p^2) (S v) = v)
    (ht : 0 ≤ t) (hsmall : 4*A*t*((p^2)⁻¹ ^ 2) ≤ 1/2) :
    (∫ x, Real.exp (t*‖S (Z x)‖^2) ∂μ) ≤
      Real.exp (P + 4*A*t * LinearMap.trace ℝ (Space k) (S ∘ₗ S)) := by
  have hB : (S ∘ₗ S).IsSymmetric := by
    intro v w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hS, hS]
  have he (v) : ⟪v,(S ∘ₗ S) v⟫_ℝ = ‖S v‖^2 := by
    rw [LinearMap.comp_apply, ← hS, real_inner_self_eq_norm_sq]
  have hq := h.square hZ hA hB (fun v => (sq_nonneg _).trans_eq (he v).symm) (sq_nonneg _)
    (fun v => (he v).trans_le (norm_resolvent hp hs v)) ht hsmall
  simp only [he] at hq
  exact hq

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
