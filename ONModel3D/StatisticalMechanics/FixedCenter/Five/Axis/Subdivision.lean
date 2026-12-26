module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Path
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

/-! Sum the dual estimates on a uniform subdivision. The quadratic error
disappears as the mesh tends to zero, leaving the radial fourth harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open LeeYang Real
open LayerBridge.Capacity (mean_mono)

theorem subdivision {T A B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (F : ℝ → ℝ)
    (h : ∀ t δ, 0 ≤ t → 0 ≤ δ → t + δ ≤ T → F t - F (t + δ) ≤ A * δ + B * δ ^ 2) :
    F 0 - F T ≤ A * T := by
  by_contra! hlt
  have hd : 0 < F 0 - F T - A*T := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (B*T^2 / (F 0 - F T - A*T))
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let δ := T / n
  have hδ : 0 ≤ δ := div_nonneg hT.le hp.le
  have he : (n : ℝ) * δ = T := mul_div_cancel₀ T hp.ne'
  have hsum (k : ℕ) (hk : (k : ℝ) * δ ≤ T) :
      F 0 - F (k * δ) ≤ A * (k * δ) + B * δ * (k * δ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hk ⊢
      have hl : (k : ℝ) * δ ≤ T := (le_add_of_nonneg_right hδ).trans hk
      linarith only [ih hl, h (k * δ) δ (by positivity) hδ hk]
  have hfin := hsum n he.le
  rw [he] at hfin
  have hs : B * δ * T < F 0 - F T - A*T := by
    rw [show B * δ * T = B * T^2 / n by unfold δ; ring, div_lt_iff₀ hp]
    exact ((div_lt_iff₀ hd).mp hn).trans_eq (mul_comm _ _)
  linarith only [hfin, hs]

namespace Model

variable {V E : Type} [Fintype V] [Fintype E] (G : Model V E) {f g : (V → ℝ) → ℝ}

theorem mean_path (hf : Continuous f) :
    mean (G.action 0) (G.test f 0) - mean (G.action (π/2)) (G.test f (π/2)) ≤
      4096 * mean (G.action 0) (radial G.d) := by
  have h := subdivision (A := 1728 * mean (G.action 0) (radial G.d))
    pi_div_two_pos (show 0 ≤ (2048 : ℝ) * Fintype.card V by positivity)
    (fun t => mean (G.action t) (G.test f t)) fun _ _ ht hh he => G.mean_step hf ht hh he
  exact h.trans (by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) G.mean_radial_nonneg)

theorem mean_dual (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ a ∈ Set.Icc 0 G.d, ∀ b ∈ Set.Icc 0 G.d, f a - g b ≤ ∑ i, (a i - b i)^4) :
    mean (G.action 0) (fun η => f (left G.d η)) -
      mean (G.action (π/2)) (fun η => g (left G.d η)) ≤
      4096 * mean (G.action 0) (radial G.d) := by
  refine le_trans (sub_le_sub ?_ ?_) (G.mean_path hf)
  · exact mean_mono (G.continuous_action _) (hf.comp (continuous_left _)) (G.continuous_test hf _)
      fun η => le_envelope_zero hf (left_mem G.hd.1 η)
  · exact mean_mono (G.continuous_action _) (G.continuous_test hf _) (hg.comp (continuous_left _))
      fun η => envelope_end_le hf hfg (left_mem G.hd.1 η)

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
