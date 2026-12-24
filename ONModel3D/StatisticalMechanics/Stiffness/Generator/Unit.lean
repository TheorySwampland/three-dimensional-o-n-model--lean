module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Planar

/-! A unit rotation of the plane moves every unit vector with unit velocity.
The general response formula of a planar phase therefore has the coefficient
`ρ` for every orthonormal pair, and the free state inherits it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β ρ : ℝ}

theorem planeRotation_skew (e f : Spin N) :
    (planeRotation e f).adjoint = -planeRotation e f := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [neg_apply, planeRotation, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_neg_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u e.val, real_inner_comm u f.val]
  ring

theorem basicRotation_skew (p q : Fin N) :
    (basicRotation p q).adjoint = -basicRotation p q :=
  planeRotation_skew ⟨EuclideanSpace.single p 1, by simp⟩ ⟨EuclideanSpace.single q 1, by simp⟩

theorem planeRotation_unit (hN : N.val = 2) {e f : Spin N} (h : ⟪e.val, f.val⟫_ℝ = 0)
    (v : Spin N) : ⟪planeRotation e f v.val, planeRotation e f v.val⟫_ℝ = 1 := by
  obtain ⟨p, q, hpq, hs⟩ := Generator.exists_plane hN
  obtain ⟨c, hc, he⟩ := Generator.planeRotation_eq hpq hs e f h
  have hv : ⟪v.val, v.val⟫_ℝ = 1 := by simp
  rw [Generator.inner_plane hpq hs] at hv
  rw [he, smul_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc, one_mul,
    Generator.basicRotation_apply, Generator.inner_plane hpq hs]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Generator.axis, PiLp.single_apply]
  simp only [hpq, hpq.symm, ite_true, ite_false]
  linear_combination hv

/-- The planar clause of the response law from the general response formula of
the phases. -/
theorem planar_response_of_phase (hβ : 0 < β)
    (hρ : 0 < ρ ↔ 0 < spontaneousMagnetization N β)
    (h : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsPhase β μ → ∃ v : Spin N,
      ∀ T S : SpinSpace N →L[ℝ] SpinSpace N, T.adjoint = -T → S.adjoint = -S →
        HasResponse β μ T S (ρ * ⟪T v.val, S v.val⟫_ℝ)) :
    N.val = 2 → (0 < ρ ↔ criticalBeta N < β) ∧
      ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState β ν ∧
        ∀ e f : Spin N, ⟪e.val, f.val⟫_ℝ = 0 →
          HasResponse β ν (planeRotation e f) (planeRotation e f) ρ := by
  intro hN
  refine planar_response hβ hρ (fun μ hμ e f he => ?_) hN
  obtain ⟨v, hv⟩ := h μ hμ
  simpa only [planeRotation_unit hN he, mul_one] using
    hv _ _ (planeRotation_skew e f) (planeRotation_skew e f)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
