module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common estimate for the inverse linear systems in all
sufficiently high orders. The empty set of variables is allowed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inverse_bound (D : ι → ι → ℕ → ℂ) {c : ℂ} (hc : c ≠ 0)
    (ht : ∀ i j, Tendsto (D i j) atTop (𝓝 (if i = j then c else 0))) :
    ∃ B > (0:ℝ), ∃ N₀, ∀ N ≥ N₀, ∀ w : ι → ℂ,
      ∑ j, ‖w j‖ ≤ B * ∑ i, ‖∑ j, w j * D i j N‖ := by
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hc0 := norm_pos_iff.mpr hc
  let ε := ‖c‖ / (2 * (m+1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : m * ε ≤ ‖c‖ / 2 := by
    unfold ε
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hh : ∀ᶠ N in atTop, ∀ i j, ‖D i j N - (if i = j then c else 0)‖ ≤ ε := by
    simp only [eventually_all]
    intro i j
    filter_upwards [(ht i j).eventually (Metric.ball_mem_nhds _ hε)] with N hN
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hN).le
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 hh
  refine ⟨(‖c‖/2)⁻¹,by positivity,N₀,fun N hn w => ?_⟩
  let S := ∑ j, ‖w j‖
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h (i) : ‖c‖ * ‖w i‖ ≤ ‖∑ j, w j * D i j N‖ + ε * S := by
    let d (j : ι) := if i = j then c else 0
    have hv : ∑ j, w j * d j = w i * c := by simp [d,mul_ite]
    have hp : ‖∑ j, w j * (D i j N - d j)‖ ≤ ε * S := by
      unfold S
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hN N hn i j) (norm_nonneg _)
    simp only [mul_sub,Finset.sum_sub_distrib,hv] at hp
    rw [mul_comm,← norm_mul]
    have hl := norm_sub_le (∑ j, w j * D i j N) ((∑ j, w j * D i j N) - w i * c)
    rw [sub_sub_cancel] at hl
    exact hl.trans (add_le_add le_rfl hp)
  have hg := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← mul_assoc] at hg
  rw [le_inv_mul_iff₀ (by positivity)]
  change ‖c‖ * S ≤ _ + m * ε * S at hg
  change ‖c‖ / 2 * S ≤ _
  linarith [mul_le_mul_of_nonneg_right he hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
