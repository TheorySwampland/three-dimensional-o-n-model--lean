module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Matrix

/-! The outer readings detect the chosen eigenspace. A finite left inverse supplies the normalization rows of the bordered systems. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

namespace Channel

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t : H →L[ℝ] H} {q : ℝ}

section

variable {W K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K} {e : W →L[ℝ] H}

theorem read_injective (h : Channel t f g D e q) : Function.Injective (g.comp e) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have he : t (e w) = e w := congrArg (fun T : W →L[ℝ] H => T w) h.fixed
  have h₁ := h.apply_inverse (e w)
  change g (e w) = 0 at hw
  have h₂ : rest t f g D (e w) = e w := by
    change t (e w - f (D (g (e w)))) = e w
    rw [hw,map_zero,map_zero,sub_zero,he]
  rw [h₂,sub_self,map_zero] at h₁
  exact h.injective (h₁.symm.trans (map_zero e).symm)

theorem detector [FiniteDimensional ℝ K] (h : Channel t f g D e q) :
    ∃ J : K →L[ℝ] W, J.comp (g.comp e) = 1 := by
  obtain ⟨J,hJ⟩ := LinearMap.exists_leftInverse_of_injective (g.comp e).toLinearMap
    (LinearMap.ker_eq_bot.mpr h.read_injective)
  exact ⟨J.toContinuousLinearMap,ContinuousLinearMap.ext fun x => DFunLike.congr_fun hJ x⟩

end

variable {κ : Type} [Fintype κ] {r : ℕ} {f : (κ → ℝ) →L[ℝ] H}
    {g : H →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ} {e : (Fin r → ℝ) →L[ℝ] H}

theorem rows (h : Channel t f g D e q) :
    ∃ n : Fin r → κ → ℝ, ∀ w : Fin r → ℝ, (∀ i, ∑ j, n i j * g (e w) j = 0) → w = 0 := by
  obtain ⟨J,hJ⟩ := h.detector
  refine ⟨fun i j => entry i j J,fun w hw => ?_⟩
  have he : J (g (e w)) = w :=
    congrArg (fun T : (Fin r → ℝ) →L[ℝ] Fin r → ℝ => T w) hJ
  exact he.symm.trans (funext fun i => (apply_eq_sum J (g (e w)) i).trans (hw i))

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
