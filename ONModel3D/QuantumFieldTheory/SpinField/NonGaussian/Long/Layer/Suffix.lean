module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Replace

/-! The finer maps have two-sided Lipschitz constants at most two. Their displacement near the parent stays within the region of the derivative estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

theorem Valid.exp_le (hp : p.Valid) {n : ℕ} (hn : n ≤ p.k)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 24) :
    Real.exp (c*p.θ*n) ≤ 2 := by
  have hd : p.δ ≤ 1/1000000 := by
    linarith only [hp.small,show 0 ≤ 1/(p.k₀:ℝ)^2 by positivity]
  have ht : c*p.θ*n ≤ 1/2 := by
    rw [mul_assoc]
    have hh := mul_le_mul_of_nonneg_left ((hp.θ_sum hn).trans hd) hc
    linarith only [hh,hc']
  exact (Real.exp_le_exp.mpr ht).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans_eq (by norm_num))

theorem Valid.suffix_le (hp : p.Valid) (hj : j ≤ p.k) (h : ℕ) (ω : Table) (x y : Space) :
    ‖p.suffix h j ω x - p.suffix h j ω y‖ ≤ 2 * ‖x-y‖ := by
  refine (norm_block_lipschitz ω hp.θ_pos.le _ _ x y).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hp.exp_le ((Nat.sub_le _ _).trans hj) (by norm_num) (by norm_num)) (norm_nonneg _)

theorem Valid.suffix_ge (hp : p.Valid) (hj : j ≤ p.k) (h : ℕ) (ω : Table) (x y : Space) :
    ‖x-y‖ ≤ 2 * ‖p.suffix h j ω x - p.suffix h j ω y‖ := by
  refine (norm_block_lower ω hp.θ_pos.le (hp.θ_small.trans (by norm_num)) (p.index h-1) (j-(h+1)) x y).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hp.exp_le ((Nat.sub_le _ _).trans hj) (by norm_num) (by norm_num)) (norm_nonneg _)

theorem Valid.suffix_sub (hp : p.Valid) (hj : j ≤ p.k) (h : ℕ) (ω : Table) (x : Space) :
    ‖p.suffix h j ω x - x‖ ≤ p.size 0 := by
  have hl : 12 * p.θ * ↑(j-(h+1):ℕ) ≤ 1 := by
    rw [mul_assoc]
    linarith only [hp.θ_sum ((Nat.sub_le j (h+1)).trans hj),hp.small,
      show 0 ≤ 1/(p.k₀:ℝ)^2 by positivity]
  refine (norm_block_sub_le ω hp.θ_pos.le _ _ x).trans ?_
  exact (mul_le_of_le_one_left (by positivity) hl).trans
    (dyadic_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))

theorem Valid.current_gradient (hp : p.Valid) (hh : h < j) (hj : j ≤ p.k) (ω : Table)
    (c : Coeff) (hx : ‖x-p.origin‖ ≤ 16*p.size 0) :
    ‖p.gradient ω‖ ≤ 2*‖fderiv ℝ (p.current h ω c) (p.suffix h j ω x)‖ := by
  have hs := hp.slope_le (Nat.le_trans hh hj) (p.replace h ω c)
    (x := p.suffix h j ω x)
    ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by
      linarith only [hx,hp.suffix_sub hj h ω x,p.size_pos 0]))
  rw [hp.gradient_replace,hp.current_eq (hh.trans_le hj)] at hs
  exact hs

theorem Valid.partial_variation (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) {n : ℕ}
    (he : p.index j = n+1) :
    Variation (p.level j ω) (n+1) 1 := he ▸ hp.variation hj ω

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
