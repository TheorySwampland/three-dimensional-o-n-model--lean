module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Summation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Keep one power of the complex argument in the variation of the forward measurement, using the same geometric majorant as on the real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory Metric
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l m n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c : ℝ} {g : (I → Z) → ℝ}
    {H M : ℝ} {x : ℕ → N W} {z : ℂ}

theorem tail_at {A C : ℝ} {u : ℕ → ℝ} {y : ℂ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : exp (2*C*‖z‖) ≤ 3/2)
    (hs : HasSum (fun k => (u k : ℂ) * z^k) y)
    (hf : ∀ k, |u k| ≤ A * coefficient C n k) :
    ‖y - u 0‖ ≤ 4*(A * (C * ((n:ℝ)+1)) * ‖z‖)*exp (2*C*‖z‖ *↑(n+1:ℕ)) := by
  rw [← hasSum_nat_add_iff' 1,sum_range_one,pow_zero,mul_one] at hs
  refine series_price hC (by positivity) (norm_nonneg z) hc hs fun i => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,pow_succ,← mul_assoc,
    mul_right_comm _ ‖z‖,← mul_assoc _ (coefficient ..)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
  exact (hf _).trans ((mul_le_mul_of_nonneg_left (higher hC _ _) hA).trans_eq (mul_assoc ..).symm)

theorem Decoupled.empty_change (h : D.Decoupled T c μ Q (fun _ => 1))
    (hq : Base μ Q q δ) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
    (hz : ‖z‖ ≤ r) {w : W} (hw : D.used w = 0) (he : D.graph w = empty) :
    ‖continuation T θ (vacuum θ w) z - 1‖ ≤
      Initial.variation (ceiling θ) (2*charge B δ η θ*r) n := by
  have hd := charge_nonneg D hq.positive
  have hr := mul_le_mul_of_nonneg_left hz (mul_nonneg zero_le_two hd)
  have hc' := (Real.exp_le_exp.mpr hr).trans hc
  have hg : ∀ _ : I → Z, (1:ℝ) ∈ Set.Icc 0 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  have ht (k : ℕ) : |N.eval W (vacuum θ w) (T θ k)| ≤
      2 * exp θ.val * coefficient (charge B δ η θ) n k := by
    have hh := h.estimate hq hg _ (vacuum_mem hw) hn k
    rw [Law.mean_const,Real.one_rpow,pow_zero,mul_one,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (vacuum_bound θ w) zero_le_two) (by unfold coefficient; positivity))
  have hm := tail_at (n := n) (A := 2 * exp θ.val)
    (u := fun i => N.eval W (vacuum θ w) (T θ i)) (by positivity) hd hc' (h.power_sum hq hg hc' _ (vacuum_mem hw)) ht
  rw [h.origin hq hw he,Law.mean_const,Complex.ofReal_one] at hm
  refine hm.trans (le_trans ?_ (error_le (θ := θ) (t := ‖z‖) hd ?_))
  · rw [error,abs_of_nonneg (norm_nonneg _)]
    exact le_of_eq (by ring)
  rwa [abs_of_nonneg (norm_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
