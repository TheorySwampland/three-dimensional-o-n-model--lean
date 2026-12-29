module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Doubling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.CoverSame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Payment
import Mathlib.Tactic.Linarith

/-! A translated finite interval retains the same straight-arm budget in the final sector estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Side.Sector (farLog armLength)

theorem Doubling.compact (hs : StripEntropy S M) (h : Doubling S) : CompactShell S := by
  intro k hk
  obtain ⟨A,hA,ha⟩ := Side.Sector.cover_same k hk
  obtain ⟨K,hK,hu⟩ := h
  refine ⟨A*(K+16),by positivity,fun β hβ b hb t => ?_⟩
  let F := farLog S (1/128) β
  let P := 2*b*(8/β)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg zero_le_two hb.1.le)
    (div_nonneg (by norm_num) hβ.1.le)
  have hn : ∀ s, 0 ≤ F s := Side.Sector.farLog_nonneg hs _ hβ.1
  have hi := Side.Sector.far_integrable hs (by norm_num : (0:ℝ) < 1/128)
    hβ.1 (t-k) (t+k)
  have ht := ha (shellLog S (armLength 8) β b) (fun s => P*F s) (K*b^(1/8:ℝ))
    (shellLog_nonneg _ _ _ hb.1) (fun s => mul_nonneg hP (hn s))
    (mul_nonneg hK (rpow_nonneg hb.1.le _)) (fun x => ?_) t (hi.const_mul P)
  · rw [integral_const_mul] at ht
    have hq : 0 ≤ ∫ s in Icc (t-k) (t+k), F s := integral_nonneg hn
    have hr : 0 ≤ b*(K/β*(∫ s in Icc (t-k) (t+k), F s)) :=
      mul_nonneg hb.1.le (mul_nonneg (div_nonneg hK hβ.1.le) hq)
    change _ ≤ _ + b*(A*(K+16)/β*(∫ s in Icc (t-k) (t+k), F s))
    unfold P at ht
    simp only [div_eq_mul_inv] at ht hr ⊢
    linarith only [ht,mul_nonneg hA hr,mul_nonneg hA (rpow_nonneg hb.1.le (1/8:ℝ))]
  exact ⟨Side.Sector.shell_integrable_time hs hβ hb x (x+log 2), by
    rw [integral_const_mul]; exact hu β hβ b hb x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
