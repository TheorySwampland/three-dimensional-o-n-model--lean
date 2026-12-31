module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Gauge
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The derivative and the affine forcing can vary from one
level to the next. Convergence, with no rate, suffices in both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E} {T : ℕ → E →L[ℝ] E} {x e : ℕ → E} {b d : E}


theorem scalar {r : ℕ → ℝ} {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1)
    (hr : ∀ n, 0 ≤ r n) (h : ∀ ε > 0, ∀ᶠ n in atTop, r (n+1) ≤ r n - δ*(r n-ε)) :
    Tendsto r atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (ε/2) (half_pos he))
  have hb (i : ℕ) : r (N+i) ≤ ε/2 + (1-δ)^i*r N := by
    induction i with
    | zero =>
      simp only [add_zero,pow_zero,one_mul]
      exact le_add_of_nonneg_left (half_pos he).le
    | succ i ih =>
      rw [pow_succ',← add_assoc]
      linarith only [hN (N+i) (Nat.le_add_right _ _),
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hl)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hl)
    (sub_lt_self (1:ℝ) hd)).mul_const (r N)
  rw [zero_mul] at ht
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [eventually_ge_atTop (N+K)] with n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right N K).trans hn)
  have hi : (1-δ)^i * r N < ε/2 := hK i (Nat.le_of_add_le_add_left hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hr _)]
  linarith only [hb i,hi]

theorem stable (hG : Summable fun j : ℕ => ‖G^j‖)
    (hT : Tendsto T atTop (𝓝 G)) (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ n, x (n+1) = T n (x n) + e n) : Tendsto x atTop (𝓝 0) := by
  have hp := cost_positive G
  let δ := (2*(cost G))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hl : δ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    unfold cost
    have hh : 0 ≤ ∑' j : ℕ, ‖G^j‖ := tsum_nonneg fun _ => norm_nonneg _
    linarith only [hh]
  have hg : Tendsto (fun n => cost G * ‖T n-G‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using ((hT.sub_const G).norm.const_mul (cost G))
  have hb : Tendsto (fun n => cost G * ‖e n‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using (he.norm.const_mul (cost G))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg (x n)) (fun n => norm_le_size hG (x n))
      (scalar hδ hl (fun n => size_nonneg G (x n)) ?_))
  intro ε hε
  filter_upwards [hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hb.eventually (gt_mem_nhds (mul_pos hδ hε))] with n ht hb'
  have h₁ := mul_le_mul_of_nonneg_right (le_of_lt ht) (norm_nonneg (x n))
  have h₂ := mul_le_mul_of_nonneg_left ((norm_add_le ((T n-G) (x n)) (e n)).trans
    (add_le_add ((T n-G).le_opNorm (x n)) le_rfl)) hp.le
  have h₃ : δ * size G (x n) ≤ ‖x n‖/2 := by
    rw [show δ = (2 * cost G)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)]
    linarith only [size_bound hG (x n)]
  rw [hx,show T n (x n) + e n = G (x n) + ((T n-G) (x n) + e n) by
    rw [_root_.sub_apply,← add_assoc,add_sub_cancel]]
  exact (decrement hG _ _).trans (by linarith only [h₁,h₂,h₃,hb'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
