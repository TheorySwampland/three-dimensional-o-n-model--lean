module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Order
import Mathlib.Tactic.Ring

/-! A power bound on a cofinal real sample suffices to prove the same order on a full real neighborhood. Divide by one support variable at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {s : ℝ} {ℓ : Filter ℝ} [ℓ.NeBot]
    {D : ℂ → ℂ} {a : ℝ → ℂ} {G L : ℂ → Finset Site → ℂ}

variable {f : ℂ → ℂ} {n : ℕ} {C : ℝ}

theorem sampled_order (hℓ : ℓ ≤ 𝓝[≠] 0) (h : AnalyticAt ℂ f 0)
    (hp : ∀ᶠ x : ℝ in ℓ, ‖f x‖ ≤ C * ‖x‖^n) :
    ∃ M : ℝ, ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖f x‖ ≤ M * ‖x‖^n := by
  have ht := Acceleration.Order.real_tendsto.mono_right nhdsWithin_le_nhds
  induction n generalizing f with
  | zero =>
    have he : ‖f 0‖ < ‖f 0‖ + 1 := lt_add_one _
    refine ⟨‖f 0‖+1,?_⟩
    filter_upwards [(h.continuousAt.tendsto.norm.comp ht).eventually (gt_mem_nhds he)] with x hx
    rw [pow_zero,mul_one]
    exact le_of_lt hx
  | succ n ih =>
    have hb : Tendsto (fun x : ℝ => C * ‖x‖^(n+1)) ℓ (𝓝 0) := by
      simpa using ((((continuous_norm.tendsto (0:ℝ)).pow (n+1)).const_mul C).mono_left
        (hℓ.trans nhdsWithin_le_nhds))
    have h₀ : f 0 = 0 := norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto
      (h.continuousAt.tendsto.norm.comp (ht.mono_left hℓ)) hb hp) (norm_nonneg _))
    have hq : ∀ᶠ x : ℝ in ℓ, ‖dslope f 0 x‖ ≤ C * ‖x‖^n := by
      filter_upwards [hp,(show ∀ᶠ x in ℓ, x ≠ 0 from
        (show ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 from self_mem_nhdsWithin).filter_mono hℓ)] with x hx hn
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hn))
      rw [Shield.Order.peel h₀,Complex.norm_real,mul_left_comm,← pow_succ']
      exact hx
    obtain ⟨M,hM⟩ := ih (h.dslope _) hq
    refine ⟨M,?_⟩
    filter_upwards [hM] with x hx
    rw [← Shield.Order.peel h₀,Complex.norm_real,pow_succ',mul_left_comm M]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem sampled_support {u a : ℝ → ℂ}
    (hℓ : ℓ ≤ 𝓝[≠] 0) (h : AnalyticAt ℂ f 0)
    (hp : ∀ᶠ x : ℝ in ℓ, f x = (x:ℂ)^n * (u x / a x))
    (ha : ∀ᶠ x : ℝ in ℓ, 1/2 < (a x).re) (hu : ∀ᶠ x : ℝ in ℓ, ‖u x‖ ≤ C) :
    ∃ M : ℝ, ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖f x‖ ≤ M * ‖x‖^n := by
  refine sampled_order (C := 2*C) hℓ h ?_
  filter_upwards [hp,ha,hu] with x hx hn hm
  have hn' : 1/2 ≤ ‖a x‖ := (hn.trans_le (Complex.re_le_norm _)).le
  rw [hx,norm_mul,norm_div,norm_pow,Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div₀ ((norm_nonneg _).trans hm) hm (by norm_num : (0:ℝ) < 1/2) hn').trans_eq
      (by ring)) (pow_nonneg (norm_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
