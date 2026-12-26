module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian.Definition

/-! Positivity, continuity and growth of a Gaussian test with negative quadratic potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian

open Stiffness Large.Wick

variable {V κ ι : Type*} [Fintype V] [Fintype κ] {B : V → Matrix κ κ ℝ}

omit [Fintype V] [Fintype κ] in
theorem symmetric (hB : ∀ x, (B x).PosSemidef) (x : V) (k l : κ) :
    B x k l = B x l k := by
  simpa using (hB x).isHermitian.apply l k

theorem cost_nonneg (hB : ∀ x, (B x).PosSemidef) (ξ : V × κ → ℝ) : 0 ≤ cost B ξ := by
  refine Finset.sum_nonneg fun x _ => ?_
  have h := (hB x).dotProduct_mulVec_nonneg (fun k => ξ (x,k))
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc]
    using h

theorem damp_pos (B : V → Matrix κ κ ℝ) (ξ : V × κ → ℝ) : 0 < damp B ξ := Real.exp_pos _

theorem damp_nonneg (B : V → Matrix κ κ ℝ) (ξ : V × κ → ℝ) : 0 ≤ damp B ξ :=
  (damp_pos B ξ).le

theorem damp_le_one (hB : ∀ x, (B x).PosSemidef) (ξ : V × κ → ℝ) : damp B ξ ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cost_nonneg hB ξ))
    zero_le_two)

theorem continuous_cost (B : V → Matrix κ κ ℝ) : Continuous (cost B) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l _ =>
      ((continuous_apply (x,k)).mul continuous_const).mul (continuous_apply (x,l))

theorem continuous_damp (B : V → Matrix κ κ ℝ) : Continuous (damp B) :=
  ((continuous_cost B).neg.div_const _).rexp

theorem tame_mul_damp (hB : ∀ x, (B x).PosSemidef)
    {r : V × κ → ℝ} {f : (V × κ → ℝ) → ℝ} (hf : Tame r f) :
    Tame r (fun ξ => f ξ * damp B ξ) := by
  refine hf.of_abs_le (hf.1.mul (continuous_damp B)) fun ξ => ?_
  rw [abs_mul, abs_of_nonneg (damp_nonneg B ξ)]
  exact mul_le_of_le_one_right (abs_nonneg _) (damp_le_one hB ξ)

theorem tame_tilted (hB : ∀ x, (B x).PosSemidef) (c : ι → V × κ → ℝ) (l : V × κ → ℝ)
    (T : Finset ι) : Tame (fun _ => 0) (tilted B c l T) :=
  tame_mul_damp hB (Predict.tame_tilted c l T)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian
end
