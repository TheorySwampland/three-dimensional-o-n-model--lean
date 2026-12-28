module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Frontier

/-! Moving a single local prediction costs the square root of its variance increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_mono mean_const
  mean_le abs_mean_le)

open Stiffness.Predict (given continuous_given overlap given_dependsOn overlap_mono
  overlap_eq overlap_diff)
variable {S T : Finset V}

theorem prediction_step (h : Control J H D) (hf : Label H E f)
    (hF : Continuous F) (hT : T ⊆ S) (i : V) (hi : f i = 0) (hC : 0 ≤ C)
    (hu : ∀ j ∈ starSet J i, mean (spinAction J H) (endpoint J H E.p f j) ≤ C) :
    mean (spinAction J H) (fun σ => score J H E f i σ * given J H S F σ) ≤
      mean (spinAction J H) (fun σ => score J H E f i σ * given J H T F σ) +
      (2*D * Real.sqrt C) * Real.sqrt (variance J H F S - variance J H F T) := by
  have hs := continuous_score J H E f i
  have hc := continuous_given (J := J) (h := H) S hF
  have ht := continuous_given (J := J) (h := H) T hF
  have he := Predict.sq_mean_mul_le (J := J) (h := H) hs (hc.fun_sub ht)
  rw [overlap_diff hF hT] at he
  have hd := sq_nonneg (2*D)
  have hb := he.trans (mul_le_mul_of_nonneg_right (score_sq h hf i hi hC hu)
    (sub_nonneg.mpr (variance_mono J H hF hT)))
  have hy := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul (mul_nonneg hd hC),Real.sqrt_mul hd,Real.sqrt_sq
    (mul_nonneg zero_le_two h.positive.le)] at hy
  simp only [mul_sub] at hy
  change mean (spinAction J H) _ ≤ _ at hy
  rw [mean_sub _ (hs.fun_mul hc) (hs.fun_mul ht) continuous_spinAction] at hy
  exact sub_le_iff_le_add'.mp hy

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
