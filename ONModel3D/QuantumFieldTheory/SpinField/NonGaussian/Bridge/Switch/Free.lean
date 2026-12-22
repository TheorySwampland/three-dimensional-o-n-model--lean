module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! Four- and six-point comparisons on the full lattice. The tests are
written out at the sites, including coincidences. Exhaustion precedes
any choice of the scale of a window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY Switch

variable {β : ℝ} (hβ : 0 ≤ β)

include hβ

theorem freeState_four_wick (a b c d : Site) :
    (∫ σ, re (point (σ a) * point (σ b) / (point (σ c) * point (σ d))) ∂(freeState β).toMeasure) ≤
    (∫ σ, re (point (σ a) / point (σ c)) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ b) / point (σ d)) ∂(freeState β).toMeasure) +
    (∫ σ, re (point (σ a) / point (σ d)) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ b) / point (σ c)) ∂(freeState β).toMeasure) := by
  refine le_of_tendsto_of_tendsto (tendsto_real hβ ?_)
    (((tendsto_real hβ ?_).mul (tendsto_real hβ ?_)).add
      ((tendsto_real hβ ?_).mul (tendsto_real hβ ?_))) ?_
  all_goals try fun_prop
  filter_upwards [eventually_subset_box {a,b,c,d}] with n hn
  have h := fourier_four_wick (freeGraph hβ (box n)) (freeGraph hβ (box n)).nonneg
    ⟨a,hn (by simp)⟩ ⟨b,hn (by simp)⟩ ⟨c,hn (by simp)⟩ ⟨d,hn (by simp)⟩
  simp only [freeGraph_real,charge_div_apply,ContinuousMonoidHom.mul_apply,evaluation_apply] at h
  exact h

theorem freeState_pair_triangle (a b u x : Site) :
    (∫ σ, re (point (σ a) * point (σ b) / point (σ x) ^ 2) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ u) / point (σ x)) ∂(freeState β).toMeasure) ≤
    (∫ σ, re (point (σ a) * point (σ u) / point (σ x) ^ 2) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ b) / point (σ x)) ∂(freeState β).toMeasure) +
    (∫ σ, re (point (σ b) * point (σ u) / point (σ x) ^ 2) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ a) / point (σ x)) ∂(freeState β).toMeasure) := by
  refine le_of_tendsto_of_tendsto ((tendsto_real hβ ?_).mul (tendsto_real hβ ?_))
    (((tendsto_real hβ ?_).mul (tendsto_real hβ ?_)).add
      ((tendsto_real hβ ?_).mul (tendsto_real hβ ?_))) ?_
  all_goals try fun_prop
  filter_upwards [eventually_subset_box {a,b,u,x}] with n hn
  have h := fourier_pair_triangle (freeGraph hβ (box n)) (freeGraph hβ (box n)).nonneg
    ⟨a,hn (by simp)⟩ ⟨b,hn (by simp)⟩ ⟨u,hn (by simp)⟩ ⟨x,hn (by simp)⟩
  simp only [freeGraph_real,charge_div_apply,ContinuousMonoidHom.mul_apply,
    ContinuousMonoidHom.pow_apply,evaluation_apply] at h
  exact h

/-- Pointwise form of `large-charge/chargecriterion.md` (5). -/
theorem freeState_six_le (x y i j : Site) :
    (∫ σ, re (point (σ x) ^ 2 / point (σ y) ^ 2) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ x) / point (σ y) * (point (σ i) / point (σ j)))
        ∂(freeState β).toMeasure) ≤
    (∫ σ, re (point (σ x) / point (σ y)) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ x) ^ 2 / point (σ y) ^ 2 * (point (σ i) / point (σ j)))
        ∂(freeState β).toMeasure) +
    (∫ σ, re (point (σ x) ^ 2 / (point (σ y) * point (σ j))) ∂(freeState β).toMeasure) *
      (∫ σ, re (point (σ y) ^ 2 / (point (σ x) * point (σ i))) ∂(freeState β).toMeasure) := by
  refine le_of_tendsto_of_tendsto ((tendsto_real hβ ?_).mul (tendsto_real hβ ?_))
    (((tendsto_real hβ ?_).mul (tendsto_real hβ ?_)).add
      ((tendsto_real hβ ?_).mul (tendsto_real hβ ?_))) ?_
  all_goals try fun_prop
  filter_upwards [eventually_subset_box {x,y,i,j}] with n hn
  have h := fourier_six_le (freeGraph hβ (box n)) (freeGraph hβ (box n)).nonneg
    ⟨x,hn (by simp)⟩ ⟨y,hn (by simp)⟩ ⟨i,hn (by simp)⟩ ⟨j,hn (by simp)⟩
  simp only [freeGraph_real,charge_div_apply,ContinuousMonoidHom.mul_apply,
    ContinuousMonoidHom.pow_apply,evaluation_apply] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
