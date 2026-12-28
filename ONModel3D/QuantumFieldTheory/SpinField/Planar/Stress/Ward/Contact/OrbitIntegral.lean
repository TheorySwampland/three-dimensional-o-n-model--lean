module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Average

/-! Integrate an orbitwise majorization on the full configuration space.
No absolute estimate is needed before the four terms cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {f g : Config 2 n → ℝ} {x : Point 2} {k : Fin 3} {i : Fin n}

def movedSum (x : Point 2) (k : Fin 3) (i : Fin n) (f : Config 2 n → ℝ)
    (y : Config 2 n) : ℝ :=
  let e := move x k i
  f y + f (e y) + f (e (e y)) + f (e (e (e y)))

theorem movedSum_integral (hf : Integrable f) (x : Point 2) (k : Fin 3) (i : Fin n) :
    Integrable (movedSum x k i f) ∧ (∫ y, movedSum x k i f y) = 4 * ∫ y, f y := by
  let e := move x k i
  have h : MeasurePreserving e := move_preserving x k i
  have h₁ := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  have h₂ := (h.integrable_comp h₁.aestronglyMeasurable).mpr h₁
  have h₃ := (h.integrable_comp h₂.aestronglyMeasurable).mpr h₂
  refine ⟨((hf.add h₁).add h₂).add h₃, ?_⟩
  change (∫ y, f y + (f ∘ e) y + (f ∘ e ∘ e) y + (f ∘ e ∘ e ∘ e) y) = _
  erw [integral_add ((hf.add h₁).add h₂) h₃, integral_add (hf.add h₁) h₂, integral_add hf h₁]
  have ht₁ := h.integral_comp' f
  have ht₂ := h.integral_comp' (f ∘ e)
  have ht₃ := h.integral_comp' (f ∘ e ∘ e)
  simp only [Function.comp_apply] at ht₂ ht₃ ⊢
  rw [ht₃, ht₂, ht₁]
  ring

theorem integral_le_movedSum (hg : Integrable g) (hgp : ∀ y, 0 ≤ g y)
    (h : ∀ᵐ y, |movedSum x k i f y| ≤ movedSum x k i g y) :
    |∫ y, f y| ≤ ∫ y, g y := by
  by_cases hf : Integrable f
  · obtain ⟨hf', hf₄⟩ := movedSum_integral hf x k i
    obtain ⟨hg', hg₄⟩ := movedSum_integral hg x k i
    have hb := abs_integral_le_integral_abs.trans
      (integral_mono_ae hf'.abs hg' h)
    rw [hf₄, hg₄, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at hb
    exact le_of_mul_le_mul_left hb (by norm_num)
  rw [integral_undef hf, abs_zero]
  exact integral_nonneg hgp

theorem movedSum_ae {P : Config 2 n → Prop} (hp : ∀ᵐ y, P y)
    (x : Point 2) (k : Fin 3) (i : Fin n) :
    ∀ᵐ y, let e := move x k i
      P y ∧ P (e y) ∧ P (e (e y)) ∧ P (e (e (e y))) := by
  have he := (move_preserving x k i).quasiMeasurePreserving
  exact hp.and ((he.ae hp).and ((he.ae (he.ae hp)).and (he.ae (he.ae (he.ae hp)))))

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
