module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A linear logarithmic time bound for the equal-radius force. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Turn

variable {S : Finset Sweep.Site → ℝ} {M K D δ : ℝ}

private theorem log_large (t : ℝ) :
    1 + log (2 + 64*exp t) ≤ (1 + log 66)*(1+|t|) := by
  have ha : 2 + 64*exp t ≤ 66*exp |t| := by
    linarith only [exp_le_exp.mpr (le_abs_self t),one_le_exp_iff.mpr (abs_nonneg t)]
  have hl := log_le_log (by positivity) ha
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hl
  linarith only [hl,mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 66)) (abs_nonneg t)]

private theorem scale (hδ : 0 < δ) (hk : 0 ≤ K) (hd : 0 ≤ D) (t I : ℝ)
    (h : δ * (exp t/2 * I - 32*K*(1+log (2+exp t/2))) ≤ D*(1+log (2+64*exp t))) :
    (exp t + exp t)*I ≤ 4*(D/δ + 32*K)*(1+log 66)*(1+|t|) := by
  have hu : 1+log (2+exp t/2) ≤ (1+log 66)*(1+|t|) := by
    refine le_trans (add_le_add le_rfl (log_le_log (by positivity) ?_)) (log_large t)
    linarith only [exp_pos t]
  have hp := (le_div_iff₀' hδ).mpr (h.trans (mul_le_mul_of_nonneg_left (log_large t) hd))
  rw [mul_div_right_comm] at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 32*K)]

/-- Keep the single logarithm from the panel argument before relaxing
the estimate to a quadratic bound on two arbitrary radii. -/
theorem force_linear (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hp : Flux.AllPanels S)
    (hg : Balance S (1/2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      (exp t + exp t) * force S (exp t) (exp t) β ≤ D*(1+|t|) := by
  obtain ⟨δ,hδ,hr⟩ := exists_range
  obtain ⟨D,hD,hd⟩ := hp _ (show 1 ≤ Panel.Chart.aperture 2 by norm_num [Panel.Chart.aperture])
  have h₀ := log_nonneg (by norm_num : (1:ℝ) ≤ 66)
  refine ⟨4*(D/δ + 32*K)*(1+log 66),by positivity,fun t β hβ => ?_⟩
  have hR := exp_pos t
  have h₁ : (1/16:ℝ) ∈ Ioc 0 (1/2) := by norm_num
  have h₂ := hg.mono hs.submod hs.site hR hR ⟨hβ.1,hβ.2.trans h₁.2⟩ h₁ hβ.2
  exact (mul_le_mul_of_nonneg_left h₂ (add_pos hR hR).le).trans
    (scale hδ hk hD t _ (shell_gain (hr _ hR).passage hs he hg hh hk hd hR))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound
end
