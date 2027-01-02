module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Term
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sum the estimate with uniform constants. The normalization at zero
and a single small choice of the test seminorm keep the logarithm positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Filter MeasureTheory Finset
open Atlas (Cell Resolution)
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel)
open Letter.Period.Magnetic
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {A α σ B C t : ℝ} {n : ℕ} {K : Kernel 2} {f : SpinTest 2}

theorem controlled {g : ℕ → ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (h : ∀ n, |g n| ≤ B*t^n) :
    Summable g ∧ |∑' n, g n| ≤ B*(1-t)⁻¹ := by
  have hs := (summable_geometric_of_lt_one ht hu).mul_left B
  have hn : ∀ n, ‖g n‖ ≤ B*t^n := by simpa only [Real.norm_eq_abs] using h
  have hg := Summable.of_norm_bounded hs hn
  refine ⟨hg,?_⟩
  rw [← Real.norm_eq_abs,← tsum_geometric_of_lt_one ht hu,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hg.norm).trans (hg.norm.tsum_le_tsum hn hs)

theorem lower {g : ℕ → ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (h : ∀ n, |g n| ≤ B*t^n) (hz : g 0 = 1) (hs : 4*(B*t) ≤ 1-t) :
    (3:ℝ)/4 ≤ ∑' n, g n := by
  have hv : ∀ n : ℕ, |g (n+1)| ≤ B*t*t^n := by
    intro n
    simpa only [pow_succ',mul_assoc] using h (n+1)
  have hm : B*t*(1-t)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr hu)]
    linarith only [hs]
  rw [(controlled ht hu h).1.tsum_eq_zero_add,hz]
  have hl := (abs_le.mp ((controlled ht hu hv).2.trans hm)).1
  linarith only [hl]

def errorCost (s : Resolution) (A B t σ : ℝ) :=
  ((A+8)/(s.N:ℝ))^σ * B * (1-t)⁻¹

theorem errorCost_nonneg (s : Resolution) (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : t < 1) :
    0 ≤ errorCost s A B t σ :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hb)
    (inv_nonneg.mpr (sub_nonneg.mpr hu.le))

namespace Envelope

variable (h : Envelope K f B C α)
include h

theorem positive (hs : 0 ≤ σ) (hu : 2*(α+σ) < 3) (ht : cost C (α+σ) < 1)
    (hz : Moment.diagonal K f 0 = 1)
    (hm : 4*(B*cost C (α+σ)) ≤ 1-cost C (α+σ)) :
    (3:ℝ)/4 ≤ Moment.generate K f :=
  lower (cost_pos h.price hu).le ht (h.original hs hu)
    (by rw [hz,Nat.factorial_zero,Nat.cast_one,inv_one,mul_one]) hm

theorem approximate (s : Resolution) (N : ℕ) (ha : 0 ≤ A)
    (hs : 0 ≤ σ) (hu : 2*(α+σ) < 3) (ht : cost C (α+σ) < 1) :
    |Moment.generate K f - polynomial s N A K f| ≤
      errorCost s A B (cost C (α+σ)) σ * ((s.b:ℝ)^(-σ))^N := by
  have hp := (cost_pos h.price hu).le
  have ho := (controlled hp ht (h.original hs hu)).1
  obtain ⟨he,hb⟩ := controlled hp ht (h.difference s N ha hs hu)
  have hm : Summable (fun n : ℕ => (n.factorial:ℝ)⁻¹ * masked s N A K f n) :=
    (ho.sub he).congr fun n => sub_sub_cancel _ _
  rw [Moment.generate,polynomial,← ho.tsum_sub hm]
  refine hb.trans_eq ?_
  rw [errorCost,decay s N ha]
  ring

end Envelope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
