module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Time

/-! Quadratic information charges and the quadratic sweep factor yield
a fourth-power seam budget, uniformly over all admitted arm lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {C d B : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

theorem bound (h : Tube.Box S U R) (ht : TranslationInvariant S) (hc : 0 ≤ C)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)
    (hB : 0 ≤ B) (he : ∀ r > 0, excess S r (8*r) ≤ B) : Leakage.SeamBudget S := by
  intro k
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(k:ℝ)/log 2)
  have hm' := (div_lt_iff₀ hl).mp hm
  have hp := rate_nonneg hc hB (S {0}) d
  refine ⟨m*(2*(8*rate (S {0}) C d B)),256,by positivity,?_⟩
  intro n hn w hv hnw t
  let f (s : ℝ) := mean S n w (exp (t+s))
  have hs := h.entropy ht
  have hf (s : ℝ) : 0 ≤ f s := mean_nonneg hs hn hv.1 hnw (exp_pos _)
  have hi (x : ℝ) : IntegrableOn f (Icc x (x+log 2)) := by
    have hu := Leakage.integrable_seam hs (by omega : 0 < n) w t (⌈|x|+1⌉₊)
    simp only [← mean_exp] at hu
    refine hu.mono_set (Icc_subset_Icc ?_ ?_)
    · linarith only [Nat.le_ceil (|x|+1),neg_le_abs x]
    · linarith only [Nat.le_ceil (|x|+1),le_abs_self x,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hk (x : ℝ) : (∫ s in Icc x (x+log 2), f s) ≤
      2*(8*rate (S {0}) C d B*(n:ℝ)^4) := by
    have ha : x ≤ x+log 2 := le_add_of_nonneg_right hl.le
    unfold f
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_comp_add_left (fun s => mean S n w (exp s)) t,
      intervalIntegral.integral_of_le (add_le_add_right ha _),← integral_Icc_eq_integral_Ioc,
      ← add_assoc,logarithm (mean S n w)]
    exact local_seam h ht hc hw hB he hn hv hnw (exp_pos _)
  simp only [← mean_exp]
  exact (band f hf hi hk hm'.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
