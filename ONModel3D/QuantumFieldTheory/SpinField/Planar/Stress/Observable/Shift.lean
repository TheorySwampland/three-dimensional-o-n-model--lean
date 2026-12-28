module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Fourier
public import ONModel3D.StatisticalMechanics.Translation

/-!
# Translation tests for signed responses

A common shift commutes with a Gibbs update when the updated region
is shifted as well. For a fixed finite region and a fixed shift, each
entry of the response defines a continuous linear form on pattern tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory
open Construction (freeCube)

variable {X U : Observable} {Λ : Finset Site} {c : Part} {L : Observable → Tensor} {δ : ℝ}

theorem shift_dependsOn (hx : DependsOn X (Λ : Set Site)) (a : Site) :
    DependsOn (X ∘ shift a) (move a Λ : Set Site) := by
  intro σ τ e
  apply hx
  intro x h
  exact e (a + x) ((mem_move a x).mpr h)

theorem IsCylinderProbe.shifted (hX : IsCylinderProbe X) (a : Site) :
    IsCylinderProbe (X ∘ shift a) := by
  obtain ⟨hX, r, hr⟩ := hX
  obtain ⟨R, hR⟩ := (eventually_subset_box (move a (box r))).exists
  exact ⟨hX.translate a, R, (shift_dependsOn hr a).mono (Finset.coe_subset.mpr hR)⟩

theorem gibbsAverage_shift (hX : Measurable X) (a : Site) (Λ : Finset Site) :
    gibbsAverage Λ X ∘ shift a = gibbsAverage (move a Λ) (X ∘ shift a) := by
  funext σ
  rw [Function.comp_apply, gibbsAverage_finite hX, gibbsAverage_finite
    (hX.comp (continuous_shift a).measurable)]
  unfold finiteExpectation
  dsimp only
  rw [← integral_movePattern a Λ, ← integral_movePattern a Λ
    (ONModel3D.weight betaChi (move a Λ) (fun x => (σ x).val))]
  simp only [Function.comp_apply, shift_fill, weight_move]

namespace IsCylinderDual

open Charge

theorem shifted_gibbs (h : IsCylinderDual c U L) (hX : IsCylinderProbe X) (a : Site)
    (Λ : Finset Site) : L (gibbsAverage Λ X ∘ shift a) = L (X ∘ shift a) := by
  rw [gibbsAverage_shift hX.1.1, h.gibbs (hX.shifted a)]

theorem shifted_vanishing (h : IsCylinderDual c U L) (hX : IsCylinderProbe X)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (ho : X ∘ rotateConfig O = -X) (a : Site) :
    L (X ∘ shift a) = 0 :=
  h.vanishing (hX.shifted a) O (funext fun σ => congrFun ho (shift a σ))

theorem shifted_cosine_zero (h : IsCylinderDual c U L) {k : Site →₀ ℤ}
    (hk : total k ≠ 0) (a : Site) : L (cosine k ∘ shift a) = 0 := by
  obtain ⟨z, hz⟩ := cosine_reverse hk
  exact h.shifted_vanishing (cosine_cylinder k) _ hz a

theorem shifted_wave (h : IsCylinderDual c U L) {k : Site →₀ ℤ} (hk : k.support ⊆ Λ)
    (z : Circle) (a : Site) :
    L (observe (wave Λ k z) ∘ shift a) = XY.re z • L (cosine k ∘ shift a) := by
  rw [observe_wave hk]
  change L (XY.re z • (cosine k ∘ shift a) - XY.im z • (sine k ∘ shift a)) = _
  have hc := (cosine_cylinder k).shifted a
  have hs := (sine_cylinder k).shifted a
  rw [h.map_sub (hc.smul _) (hs.smul _), h.map_smul hc, h.map_smul hs,
    h.shifted_vanishing (sine_cylinder k) _ (sine_reverse k), smul_zero, sub_zero]

/-- No uniformity in the translation or in the finite region is needed. -/
theorem shifted_form (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (Λ : Finset Site) (a : Site) (i j : Fin 3) :
    ∃ T : C(Pattern 2 Λ, ℝ) →L[ℝ] ℝ, ∀ F, T F = L (observe F ∘ shift a) i j := by
  obtain ⟨C, hC, hc⟩ := hb i j
  obtain ⟨n, hn, hs⟩ := (hc.and (eventually_subset_box (move a Λ))).exists
  let T : C(Pattern 2 Λ, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun F => L (observe F ∘ shift a) i j
    map_add' := by
      intro F G
      exact congrFun (congrFun (h.map_add ((observe_cylinder F).shifted a)
        ((observe_cylinder G).shifted a)) i) j
    map_smul' := by
      intro k F
      exact congrFun (congrFun (h.map_smul ((observe_cylinder F).shifted a) k) i) j }
  refine ⟨T.mkContinuous (C * (n : ℝ) ^ (3 + δ)) ?_, fun F => rfl⟩
  intro F
  rw [Real.norm_eq_abs]
  refine (hn _ ((observe_cylinder F).shifted a).1
    ((shift_dependsOn (observe_dependsOn F) a).mono (Finset.coe_subset.mpr hs))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono (μ := (freeCube n).toMeasure)
      (((observe_cylinder F).shifted a).1.abs.integrable (freeCube n))
      (integrable_const ‖F‖) (fun σ => by
        change |F (fun x => shift a σ x.val)| ≤ ‖F‖
        rw [← Real.norm_eq_abs]
        exact F.norm_coe_le_norm _))

end IsCylinderDual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
