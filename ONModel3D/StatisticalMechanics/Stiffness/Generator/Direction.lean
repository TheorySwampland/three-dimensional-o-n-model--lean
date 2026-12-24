module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Result

/-! The response formula for an arbitrary direction of the magnetization. A
rotation carries the direction to a coordinate axis, where the formula reduces
to coordinate rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram Generator
open scoped InnerProductSpace

variable {N : ℕ+} {β ρ m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

theorem Generator.exists_rotate_axis (e : Spin N) (a : Fin N) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U e.val = axis a :=
  ⟨(ℝ ∙ (e.val - axis a))ᗮ.reflection, Submodule.reflection_sub (by simp [axis])⟩

theorem IsPhase.rotate (hν : IsPhase β ν) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    IsPhase β (rotateLaw U ν) :=
  ⟨stationary_rotate U hν.stationary, gibbs_rotate U hν.gibbs, by
    rw [magnetization_rotate, U.norm_map, hν.length]⟩

/-- Coordinate responses of the phases along one axis give the response of
every phase, for all pairs of skew generators. -/
theorem response_every_direction (hβ : 0 < β) (a : Fin N)
    (h : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsPhase β μ →
      magnetization μ = m • EuclideanSpace.single a 1 → ∀ q, q ≠ a →
        HasResponse β μ (basicRotation a q) (basicRotation a q) ρ)
    (h₀ : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsPhase β μ →
      magnetization μ = m • EuclideanSpace.single a 1 → ∀ p q, p ≠ a → q ≠ a → p ≠ q →
        HasResponse β μ (basicRotation p q) (basicRotation p q) 0)
    (hν : IsPhase β ν) {e : Spin N} (hm : magnetization ν = m • e.val)
    (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
    HasResponse β ν T S (ρ * ⟪T e.val, S e.val⟫_ℝ) := by
  obtain ⟨U, hU⟩ := exists_rotate_axis e a
  have hu := hν.rotate U
  have ha : magnetization (rotateLaw U ν) = m • EuclideanSpace.single a 1 := by
    rw [magnetization_rotate, hm, map_smul, hU]
  have hr := hu.response_axis hβ ha (h _ hu ha) (h₀ _ hu ha) (conjugate_skew U hT)
    (conjugate_skew U hS)
  have hs : U.symm (axis a) = e.val := by rw [← hU, U.symm_apply_apply]
  rw [conjugate_apply, conjugate_apply, U.inner_map_map, hs] at hr
  exact (response_rotate U).mpr hr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
