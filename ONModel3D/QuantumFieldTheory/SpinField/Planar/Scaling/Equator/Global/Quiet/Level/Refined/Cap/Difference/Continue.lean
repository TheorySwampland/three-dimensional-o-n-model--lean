module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Rapid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagation of a vanishing interval along any chain of rapid germs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set Filter
open scoped Topology

variable {f g : ℝ → ℝ} {a b ε u : ℝ} {n k : ℕ}

private theorem end_value (hf : Rapid f u) (ha : a < u) (hz : ∀ x ∈ Ioo a u, f x = 0) :
    ∃ v > u, ∀ x ∈ Ico u v, f x = 0 := by
  obtain ⟨U,hU,h⟩ := hf (1/32) (by norm_num)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt ha (sub_lt_self u hδ))
  obtain ⟨hac,hdc⟩ := max_lt_iff.mp hc
  refine ⟨min (u+δ) (2*u-c),lt_min (by linarith only [hδ]) (by linarith only [hc']),?_⟩
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx.2
  have hh : ∀ᶠ n : ℕ in atTop, ‖f x‖ ≤ (1/2:ℝ)^n := by
    filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
    let d := (x-c)/(4*n)
    have hd' : 0 ≤ d := div_nonneg (sub_nonneg.mpr (hc'.le.trans hx.1)) (by positivity)
    have he : c+↑(4*n:ℕ)*d = x := by
      unfold d
      push_cast
      field_simp
      ring
    have hl (i : ℕ) : c ≤ c+(i:ℝ)*d := le_add_of_nonneg_right (by positivity)
    have hp (i : ℕ) (hi : i ≤ 4*n) : c+(i:ℝ)*d ≤ x :=
      le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (show (i:ℝ) ≤ ↑(4*n:ℕ) by exact_mod_cast hi) hd') c) he.le
    have hu := hn c d (fun i hi => hd (by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [hl i,hp i hi,hdc,hx₁]))
    have hb : ∀ k ≤ 4*n, ‖(fwdDiff (1:ℕ))^[k] (line f c d) 0‖ ≤ (1/32:ℝ)^n := by
      intro k hk
      rcases le_or_gt (2*n) k with h₀|h₀
      · rw [Real.norm_eq_abs]
        exact hu k ⟨h₀,hk⟩
      refine le_trans (norm (line f c d) 0 k (B := 0) ?_) (by simp)
      intro i hi
      have ht := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ ↑(2*n:ℕ) by
        exact_mod_cast (show i ≤ 2*n by obtain ⟨_,_⟩ := hi; omega)) hd'
      push_cast at ht he
      have h₁ : c+(i:ℝ)*d < u := by linarith only [ht,he,hx₂]
      rw [line,hz _ ⟨hac.trans_le (hl i),h₁⟩,norm_zero]
    have hm := recover _ hb
    rw [line,he,pow_mul,← mul_pow,show (2:ℝ)^4*(1/32)=1/2 by norm_num] at hm
    exact hm
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hh)

theorem through (hf : ∀ x ∈ Ioc a b, Rapid f x) (hab : a < b)
    (hz : ∀ᶠ x in 𝓝[>] a, f x = 0) : f b = 0 := by
  let S := {u : ℝ | u ≤ b ∧ ∀ x ∈ Ioo a u, f x = 0}
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hz
  have hm : min b c ∈ S := ⟨min_le_left ..,fun x hx => hc' ⟨hx.1,hx.2.trans_le (min_le_right ..)⟩⟩
  have hs : S.Nonempty := ⟨_,hm⟩
  have hb : b ∈ upperBounds S := fun _ hx => hx.1
  have hu := csSup_le hs hb
  have ha := (lt_min hab hc).trans_le (le_csSup ⟨_,hb⟩ hm)
  have he : ∀ x ∈ Ioo a (sSup S), f x = 0 := by
    intro x hx
    obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup hs hx.2
    exact hv.2 x ⟨hx.1,hv'⟩
  obtain ⟨v,hv,hv'⟩ := end_value (hf _ ⟨ha,hu⟩) ha he
  rcases hu.eq_or_lt with h|h
  · exact hv' b ⟨h.le,h ▸ hv⟩
  have hm' : min b v ∈ S := by
    refine ⟨min_le_left ..,fun x hx => ?_⟩
    rcases lt_or_ge x (sSup S) with hx'|hx'
    · exact he x ⟨hx.1,hx'⟩
    exact hv' x ⟨hx',hx.2.trans_le (min_le_right ..)⟩
  exact False.elim ((lt_min h hv).not_ge (le_csSup ⟨_,hb⟩ hm'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
