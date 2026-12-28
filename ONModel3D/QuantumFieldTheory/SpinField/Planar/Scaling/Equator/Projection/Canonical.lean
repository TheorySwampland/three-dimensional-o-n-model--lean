module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Moving

/-!
# Identifying modular motion from real scalar strip tests

The image of the positive graph block is dense in the real space.
It suffices to use it on the moving probe, so neither a vector-valued
hypothesis nor boundedness in the complex span norm is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar.Data

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm ClosedSubmodule Complex
open scoped Real InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {v : ℝ → H} {B : ℂ → H →L[ℝ] ℂ} {x : H} (h : Data S v B)

include h

theorem motion_eq (t : ℝ) : v t = motion S t (v 0) := by
  have he (x : H) (hx : x ∈ S.toClosedSubmodule) :
      ⟪polar S x, motion S (-t) (v t)⟫_ℂ = ⟪polar S x, v 0⟫_ℂ := by
    refine closure_minimal ?_ (isClosed_eq ((polar S).continuous.inner continuous_const)
      ((polar S).continuous.inner continuous_const)) (modulus_total S x hx)
    rintro _ ⟨y, hy, rfl⟩
    have hh := (h.constant hy t).trans (h.constant hy 0).symm
    rw [h.bottom hy, h.bottom hy, motion_zero] at hh
    change ⟪polar S (modulus S y), motion S (-t) (v t)⟫_ℂ =
      ⟪polar S (modulus S y), v 0⟫_ℂ
    rw [polar_modulus, ← (motion S t).inner_map_map, ← motion_add, add_neg_cancel, motion_zero]
    exact hh
  have hm : motion S (-t) (v t) = v 0 :=
    Borchers.test_ext S (fun _ hx => he _ (zeroOperator_mem S hx))
  rw [← hm, ← motion_add, add_neg_cancel, motion_zero]

theorem reflection (hx : x ∈ S.toClosedSubmodule) :
    B (π * I) x = ⟪x, polar S (v 0)⟫_ℂ := by
  have hc : IsClosed {u : H | B (π * I) u = ⟪u, polar S (v 0)⟫_ℂ} :=
    isClosed_eq (B _).continuous (continuous_id.inner continuous_const)
  refine closure_minimal ?_ hc (modulus_total S x hx)
  rintro _ ⟨y, hy, rfl⟩
  have ht := top (B := B) hy 0
  rw [ofReal_zero, zero_add, motion_zero] at ht
  have hb := h.constant hy 0
  rw [h.bottom hy, motion_zero, ht] at hb
  change B (π * I) (modulus S y) = ⟪modulus S y, polar S (v 0)⟫_ℂ
  have hj : ⟪polar S (modulus S y), polar S (polar S (v 0))⟫_ℂ =
      ⟪polar S (v 0), modulus S y⟫_ℂ := conjugation_inner S _ _
  rw [polar_modulus, polar_twice] at hj
  rw [← hb, hj, ← inner_conj_symm, conj_eq_iff_im]
  exact mem_symplComp_iff.mp (polar_mem (h.real 0)) _ (modulus_real hy)

theorem crossing :
    ∃ F : ℂ → H, Bisognano.Crossing S F ∧ F 0 = v 0 ∧
      (∀ t : ℝ, F t = v t) ∧
      ∀ x ∈ S.toClosedSubmodule, ⟪x, F (π * I)⟫_ℂ = B (π * I) x := by
  let F := power S (v 0)
  have hg := Graph.fixed (h.real 0)
  have hc : Bisognano.Crossing S F :=
    ⟨(power_analytic hg).1, (power_analytic hg).2,
      ⟨max ‖v 0‖ ‖v 0‖, fun _ hz => power_le hg hz⟩,
      fun t => by rw [show F t = _ from power_real hg t]; exact motion_mem (h.real 0) t,
      fun t => by rw [show F (t + π * I) = _ from power_top hg t]; exact polar_mem (motion_mem (h.real 0) t)⟩
  have he (t : ℝ) : F t = v t := (power_real hg t).trans (h.motion_eq t).symm
  have h₀ : F 0 = v 0 := by simpa only [ofReal_zero] using he 0
  refine ⟨F, hc, h₀, he, fun x hx => ?_⟩
  rw [hc.reflection, h₀, h.reflection hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar.Data
end
