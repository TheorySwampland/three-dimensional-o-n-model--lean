module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! A private draw within each cell of a finite partition. The word
can be read back from the resulting observation. Each cell receives
unit total weight, regardless of its reference mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel

open MeasureTheory

structure Decoder (W X : Type) [Fintype W] [MeasurableSpace W] [MeasurableSpace X]
    (ρ : Measure X) where
  word : X → W
  measurable : Measurable word
  weight : X → ℝ
  integrable : Integrable weight ρ
  positive : ∀ᵐ x ∂ρ, 0 < weight x
  unit : ∀ w, (∫ x in word ⁻¹' {w}, weight x ∂ρ) = 1

namespace Decoder

variable {W X : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace X] {ρ : Measure X}

theorem decompose (word : X → W) (hw : Measurable word) {g : X → ℝ}
    (hg : Integrable g ρ) (f : W → ℝ) :
    Integrable (fun x => g x * f (word x)) ρ ∧
      (∫ x, g x * f (word x) ∂ρ) =
        ∑ w, (∫ x in word ⁻¹' {w}, g x ∂ρ) * f w := by
  classical
  let F (w : W) (x : X) := (word ⁻¹' {w}).indicator g x * f w
  have hi (w : W) (_ : w ∈ Finset.univ) : Integrable (F w) ρ :=
    (hg.indicator (hw (measurableSet_singleton w))).mul_const _
  have he (x : X) : g x * f (word x) = ∑ w, F w x := by
    rw [Finset.sum_eq_single (word x)]
    · simp [F]
    · intro w _ h
      simp [F,Set.indicator,Ne.symm h]
    simp
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold F
  rw [integral_mul_const,integral_indicator (hw (measurableSet_singleton w))]

theorem balance (D : Decoder W X ρ) (f : W → ℝ) :
    (∫ x, D.weight x * f (D.word x) ∂ρ) = ∑ w, f w := by
  rw [(decompose D.word D.measurable D.integrable f).2]
  simp_rw [D.unit,one_mul]

def normalized (word : X → W) (hw : Measurable word) (g : X → ℝ)
    (hg : Integrable g ρ) (hp : ∀ᵐ x ∂ρ, 0 < g x)
    (hn : ∀ w, 0 < ∫ x in word ⁻¹' {w}, g x ∂ρ) : Decoder W X ρ where
  word := word
  measurable := hw
  weight := fun x => g x * (∫ y in word ⁻¹' {word x}, g y ∂ρ)⁻¹
  integrable := (decompose word hw hg (fun w => (∫ y in word ⁻¹' {w}, g y ∂ρ)⁻¹)).1
  positive := hp.mono fun x hx => mul_pos hx (inv_pos.mpr (hn _))
  unit := by
    intro w
    have h : ∀ᵐ x ∂ρ.restrict (word ⁻¹' {w}), word x = w :=
      ae_restrict_mem (hw (measurableSet_singleton w))
    refine (integral_congr_ae (g := fun x => g x *
      (∫ y in word ⁻¹' {w}, g y ∂ρ)⁻¹) (h.mono fun x hx => by rw [hx])).trans ?_
    rw [integral_mul_const,mul_inv_cancel₀ (hn w).ne']

end Decoder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel
end
