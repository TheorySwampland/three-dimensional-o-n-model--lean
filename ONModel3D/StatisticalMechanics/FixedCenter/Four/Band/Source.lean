module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Field
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Interpolate
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Source

/-! Apply the chessboard bound to the full source. For a source on the first
replica also use the gradient bound, regularizing the inverse Laplacian at
the mass determined by the homogeneous envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band

open Filter MeasureTheory PhaseDiagram Infrared StatMech.FrontierA
open Five.Band (Space reading continuous_reading LinearCost massive energy_massive)
open scoped InnerProductSpace

variable {N : ℕ+} {β A C τ : ℝ} {F : Spin N → ℝ} {k : ℕ}

def Fields (β : ℝ) (F : Spin N → ℝ) (A : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ᶠ k in atTop,
    Projection.Envelope (torusLaw N β (dyadicProjection k)).toMeasure (reading F)
      (A * τ^r * Fintype.card (DyadicTorus k)) (A / τ^(2-r))

theorem fields (hβ : 0 ≤ β) (hF : Continuous F) (hA : 0 < A) (hp : Homogeneous β F A) :
    ∃ C : ℝ, 0 < C ∧ Fields β F C := by
  obtain ⟨C,hC,hc⟩ := uniform_price hF hA hp
  refine ⟨C,hC, fun τ hτ => ?_⟩
  filter_upwards [hc τ hτ] with k hk w
  have hb := Five.Band.field_of_uniform hβ hF (q := fun s => C * price τ s) hk w.ofLp
  simp only [price, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  simp only [reading, PiLp.inner_apply, Real.inner_apply, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]
  refine hb.trans_eq ?_
  congr 1
  ring

private theorem gradient (h : PolynomialField.Bound β F C) (u : Space k) :
    (∫ σ, Real.exp (2 * ⟪massive 0 u, reading F σ⟫_ℝ)
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤ Real.exp (2*C*isingTorusDirichlet u.ofLp) := by
  have h₁ (x) : torusLaplace ((2:ℝ) • u.ofLp) x = 2 * torusLaplace u.ofLp x := by
    simp only [torusLaplace, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_sub]
  have he := h ((2:ℝ) • u.ofLp)
  have h₂ : massive 0 u = WithLp.toLp 2 (torusLaplace u.ofLp) :=
    by
      change (0:ℝ) • u + WithLp.toLp 2 (torusLaplace u.ofLp) = _
      rw [zero_smul, zero_add]
  rw [h₂]
  simp only [PiLp.inner_apply, reading, Real.inner_apply, Finset.mul_sum]
  simp only [h₁, mul_assoc, isingTorusDirichlet_smul] at he
  exact he.trans_eq (by congr 1; ring)

theorem Fields.source (h : Fields β F A) (hF : Continuous F) (hA : 0 < A)
    (hg : PolynomialField.Bound β F C) (hC : 0 ≤ C) (hτ : 0 < τ) :
    ∀ᶠ k in atTop, ∀ S : Space k →ₗ[ℝ] Space k, (∀ v, massive (τ ^ (2-r)) (S v) = v) →
      LinearCost (torusLaw N β (dyadicProjection k)).toMeasure (reading F) S
        (A * τ ^ r * Fintype.card (DyadicTorus k)) (4*A+2*C) := by
  filter_upwards [h τ hτ] with k hk S hs v
  let m := τ ^ (2-r)
  let u := S v
  have hm : 0 < m := by unfold m; positivity
  have hu : massive m u = v := hs v
  have hv : v = m • u + massive 0 u := by
    change v = m • u + ((0:ℝ) • u + WithLp.toLp 2 (torusLaplace u.ofLp))
    rw [zero_smul, zero_add]
    exact hu.symm
  have he : ⟪v, S v⟫_ℝ = m*‖u‖^2 + isingTorusDirichlet u.ofLp :=
    (congrArg (fun w => ⟪w,u⟫_ℝ) hu.symm).trans (energy_massive m u)
  have hd : 0 ≤ isingTorusDirichlet u.ofLp :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have id (σ) : ⟪v, reading F σ⟫_ℝ = ⟪m • u, reading F σ⟫_ℝ + ⟪massive 0 u, reading F σ⟫_ℝ :=
    (congrArg (fun w => ⟪w, reading F σ⟫_ℝ) hv).trans (inner_add_left _ _ _)
  simp only [id, he]
  have hr (w : Space k) : Continuous fun σ => ⟪w, reading F σ⟫_ℝ :=
    continuous_const.inner (continuous_reading hF)
  refine Five.Harmonic.integral_exp_add_le (hr _) (hr _) ?_ ?_
  · have hw := hk ((2:ℝ) • m • u)
    rw [show τ ^ (2-r) = m from rfl, norm_smul, norm_smul, Real.norm_of_nonneg hm.le,
      Real.norm_of_nonneg zero_le_two] at hw
    simp only [real_inner_smul_left] at hw ⊢
    refine hw.trans (Real.exp_le_exp.mpr (add_le_add_right ?_ _))
    have ht : A/m * (2 * (m*‖u‖))^2 = 4*A * (m*‖u‖^2) := by field_simp; ring
    rw [ht]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hd)
      (by positivity) (by positivity)
  · refine (gradient hg u).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_of_le (by positivity) ?_))
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (by positivity))
      hd (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band
end
