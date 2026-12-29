module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CrossCost

/-! A single threshold reduces a varying finite score to an event,
with a loss depending on the total mass of the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

variable {M t δ : ℝ}

theorem threshold_transfer (hz : Integrable Z vacuum) (hn : ∀ σ, 0 ≤ Z σ)
    (hm : (∫ σ, Z σ ∂vacuum) ≤ M) (hx : Valid X) (hy : Valid Y)
    (ht : 0 < t) (he : ∀ σ, t * Y σ ≤ X σ ∧ X σ ≤ t + Y σ)
    (hs : (∫ σ, X σ ∂vacuum) < t * δ)
    (hl : (∫ σ, Y σ ∂vacuum) < δ → (∫ σ, Z σ * Y σ ∂vacuum) < ε) :
    (∫ σ, Z σ * X σ ∂vacuum) < t * M + ε := by
  have h₁ : t * (∫ σ, Y σ ∂vacuum) ≤ ∫ σ, X σ ∂vacuum := by
    rw [← integral_const_mul]
    exact integral_mono ((hy.int vacuum).const_mul t) (hx.int vacuum) (fun σ => (he σ).1)
  have h₂ := hl (lt_of_mul_lt_mul_left (h₁.trans_lt hs) ht.le)
  have h₃ := integrable_product hz hy
  have h₄ := integral_mono (integrable_product hz hx) ((hz.const_mul t).add h₃) fun σ => by
    change Z σ * X σ ≤ t * Z σ + Z σ * Y σ
    rw [mul_comm t,← mul_add]
    exact mul_le_mul_of_nonneg_left (he σ).2 (hn σ)
  rw [integral_add' (hz.const_mul t) h₃,integral_const_mul] at h₄
  exact h₄.trans_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hm ht.le) h₂)

theorem small_square (hc : 0 < C) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ a b : ℝ, a < δ → b^2 ≤ C*a + η → b < ε := by
  refine ⟨ε^2/2/C,by positivity,ε^2/2,by positivity,fun a b ha hb => ?_⟩
  have h := (lt_div_iff₀' hc).mp ha
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  linarith only [h,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
