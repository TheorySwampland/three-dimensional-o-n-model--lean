module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Shoulder

/-! Keep the same single-shoulder errors in both the radial estimate
and the circular measurement. No uniform bound on the full contact rate
is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open Window.Pulse
open Potential.Radial (armDifference shortfall)
open Front (core mask mask_valid core_mask)

variable {S : Finset Sweep.Site → ℝ} {g : ℝ → ℝ → ℝ} {b : ℕ → ℝ}
    {M B D K H E : ℝ} {U : ℕ → ℝ → ℝ}

theorem Shoulder.expense (h : Shoulder S g b U) (hl : Leakage S b)
    (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (hL : Window.Pulse.Lattice (arm S) (Tube.reading S) D K H E)
    (hg : ∀ u ∈ Ioc 0 B, ∀ t k, IntegrableOn (fun s => g u (t+s)) (Potential.band k)) :
    Expense S g b := by
  obtain ⟨C,hC,hC'⟩ := strip_bound hs (hL.strip.mono fun _ hx => hx.2)
  intro k
  obtain ⟨A,hA,hA'⟩ := h.sum k
  obtain ⟨F,hF,hF'⟩ := hl k
  let V := volume.real (Potential.band k)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨A + F + V*C,fun j t => ∫ s in Potential.band k, U j (t+s),
    fun _ _ => integral_nonneg fun _ => h.nonneg _ _,?_,?_⟩
  · intro m t
    rw [← integral_finsetSum _ (fun j _ => h.localCost j t k)]
    have hle : A ≤ A + F + V*C := by linarith only [hF,mul_nonneg hV hC]
    refine (hA' m t).trans (mul_le_mul_of_nonneg_right hle ?_)
    exact add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m)))
  filter_upwards [h.bound,hF',(hb.small.mono_right nhdsWithin_le_nhds).eventually_le_const
    zero_lt_one] with j hj hf hsmall t
  have hp := (hb.valid j).1
  have he : b j ≤ b j ^ (1/32:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hp hsmall
      (by norm_num : (1/32:ℝ) ≤ 1)
  refine (h.window hs hC hC' hp hj (hg _ (hb.valid j) t k)).trans ?_
  have hc := mul_le_mul_of_nonneg_left he (mul_nonneg hV hC)
  have hv : 0 ≤ A * b j ^ (1/32:ℝ) := mul_nonneg hA (rpow_nonneg hp.le _)
  unfold V at *
  linarith only [hf t,hc,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
