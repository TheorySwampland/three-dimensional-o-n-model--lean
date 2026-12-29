module

public import ONModel3D.Definition

/-! The auxiliary weights use a common denominator and have total mass at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory

local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {B : ℝ} {F : I → Ω → ℝ}

def weight (B : ℝ) (F : I → Ω → ℝ) (i : I) (σ : Ω) : ℝ :=
  F i σ / (B + ∑ j, F j σ)

theorem denominator_pos (hB : 0 < B) (hn : ∀ i σ, 0 ≤ F i σ) (σ : Ω) :
    0 < B + ∑ j, F j σ :=
  add_pos_of_pos_of_nonneg hB (Finset.sum_nonneg fun j _ => hn j σ)

theorem continuous_weight (hB : 0 < B) (hf : ∀ i, Continuous (F i))
    (hn : ∀ i σ, 0 ≤ F i σ) (i : I) : Continuous (weight B F i) :=
  (hf i).div (continuous_const.add (continuous_finsetSum _ fun j _ => hf j))
    (fun σ => (denominator_pos hB hn σ).ne')

theorem weight_nonneg (hB : 0 < B) (hn : ∀ i σ, 0 ≤ F i σ) (i : I) (σ : Ω) :
    0 ≤ weight B F i σ :=
  div_nonneg (hn i σ) (denominator_pos hB hn σ).le

theorem sum_weight (hB : 0 < B) (hn : ∀ i σ, 0 ≤ F i σ) (σ : Ω) :
    ∑ i, weight B F i σ ≤ 1 := by
  unfold weight
  rw [← Finset.sum_div,div_le_one (denominator_pos hB hn σ)]
  exact le_add_of_nonneg_left hB.le

theorem sum_mean_weight (ξ : ProbabilityMeasure Ω) (hB : 0 < B)
    (hf : ∀ i, Continuous (F i)) (hn : ∀ i σ, 0 ≤ F i σ) :
    ∑ i, (∫ σ, weight B F i σ ∂ξ.toMeasure) ≤ 1 := by
  have hi (i : I) : Integrable (weight B F i) ξ.toMeasure :=
    (continuous_weight hB hf hn i).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ fun i _ => hi i]
  exact (integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const (1:ℝ))
    (sum_weight hB hn)).trans_eq (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
