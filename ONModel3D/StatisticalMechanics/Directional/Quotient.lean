module

public import ONModel3D.StatisticalMechanics.Directional.Deletion

/-! The marginal density ratio for one changed exterior edge,
ising-ii/random.md, lines 101–106. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {U : Finset Site} {i j : Site}

theorem marginal_ratio (hi : i ∈ U) (hj : j ∈ outside U i) (z : M.Record)
    (b : Boundary N) (σ : SpinConfiguration N) (s t x : Spin N) :
    (M.marginal hi z (Function.update b (i,j) s) σ).val x /
      (M.marginal hi z (Function.update b (i,j) t) σ).val x =
      (M.normal U z (Function.update b (i,j) t) σ /
        M.normal U z (Function.update b (i,j) s) σ) *
      Real.exp (β * ⟪s.val - t.val, x.val⟫_ℝ) := by
  rw [M.marginal_val, M.marginal_val, M.slice_pin hi, M.slice_pin hi,
    M.normal_agree z (agrees_pin_update U i j b s x),
    M.normal_agree z (agrees_pin_update U i j b t x), div_div_div_comm,
    mul_div_mul_right _ _ (M.normal_pos (U.erase i) z (pin b i x) (Function.update σ i x)).ne',
    mul_div_mul_right _ _ (M.prob_pos x (z i)).ne', ← Real.exp_sub,
    ← mul_sub, fieldSum_sub hj, div_eq_mul_inv, inv_div, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
