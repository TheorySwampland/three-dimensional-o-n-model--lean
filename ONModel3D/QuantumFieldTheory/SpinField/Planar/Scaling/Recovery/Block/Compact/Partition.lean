module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Project

/-! # Averaging the joint density over the cells of a finite observation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

open Variation (average project_error integrable_code)

theorem Approx.partition [IsProbabilityMeasure μ] (h : Approx μ mB K n ε)
    (hb : mB ≤ m) (hi : Integrable K (μ.prod μ)) :
    ∃ f : Ω → Fin n, Measurable[mB] f ∧
      (∫ q, |K q - average μ f (fun y => K (q.1,y)) q.2| ∂μ.prod μ) ≤ 2*ε := by
  obtain ⟨f,hf,g,hg,hd⟩ := h
  have hm := hf.mono hb le_rfl
  have h₀ := integrable_code hm hg
  refine ⟨f,hf,?_⟩
  rw [← integral_prod_swap]
  have he := project_error hm hi.swap h₀.swap (fun x z y hx =>
    congrArg (fun k => g k y) hx)
  exact he.trans (mul_le_mul_of_nonneg_left
    ((integral_prod_swap (μ := μ) (ν := μ) (fun q => |K q - g (f q.2) q.1|)).trans_le hd)
    zero_le_two)

open StatisticalMechanics
open NonGaussian (betaChi)
open Cell (information information_le)

theorem partition {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ A B : Set Site,
        (A ⊆ (box (M*n) : Set Site) ∨ B ⊆ (box (M*n) : Set Site)) →
        (∀ x ∈ A, ∀ y ∈ B, 12*(n:ℝ) ≤ ‖x-y‖) →
        let μ := ν.toMeasure
        (∃ K, Joint μ (information A) (information B) K) ∧
          ∀ K, Joint μ (information A) (information B) K → Moment μ K C ∧
            ∃ f : SpinConfiguration 2 → Fin N, Measurable[information B] f ∧
              (∫ q, |K q - average μ f (fun y => K (q.1,y)) q.2| ∂μ.prod μ) ≤ ε := by
  obtain ⟨C,hC,h⟩ := uniform hν ht M
  refine ⟨C,hC,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  refine ⟨N,fun n hn A B hb hs => ?_⟩
  obtain ⟨hx,hk⟩ := hN n hn A B hb hs
  refine ⟨hx,fun K hK => ⟨(hk K hK).1,?_⟩⟩
  simpa only [mul_div_cancel₀ ε two_ne_zero] using
    (hk K hK).2.partition (information_le B) hK.integrable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
