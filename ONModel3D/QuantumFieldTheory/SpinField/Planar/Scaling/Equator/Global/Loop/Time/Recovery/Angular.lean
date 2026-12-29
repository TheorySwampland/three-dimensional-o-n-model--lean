module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The hard angular error at half the sampled aperture is paid
on each fixed window. Multiplication of the signed allowance by
the loss rate takes place before any change in that coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)

open Probe.Straight

theorem Cost.vary {F : ℕ → ℝ → ℝ} {c : ℕ → ℝ} (h : Cost t γ F)
    (hK : 0 ≤ K) (hc : ∀ᶠ j in atTop, c j ∈ Icc 0 K) :
    Cost t γ (fun j s => c j * F j s) := by
  constructor
  · filter_upwards [h.regular] with j hj a b
    exact (hj a b).const_mul _
  intro a b hab
  obtain ⟨U,hU,hu⟩ := h.upper a b hab
  refine ⟨K*U,by positivity,?_⟩
  filter_upwards [hu,hc] with j hj hk
  filter_upwards [hj] with i hi
  rw [intervalIntegral.integral_const_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hi hk.1).trans
    (mul_le_mul_of_nonneg_right hk.2 (by positivity))

theorem Calm.angular (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j => smooth α
      (loss (entropy ν) (exp (aperture z j)/2) (Drift.span j))) := by
  obtain ⟨D,hD,G,hG,hg⟩ := h.signal hν
  obtain ⟨C,hC,hc⟩ := Retained.loss hν h.alpha h.slow
  have hF := (Cost.rate t γ (show 0 ≤ C*(1+D) by positivity)).add
    (hG.vary (c := fun j => C * exp (-γ*j)) hC (.of_forall fun j =>
      ⟨by positivity,mul_le_of_le_one_right hC
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr h.gamma.le) (Nat.cast_nonneg _)))⟩))
  have hs := Plane.strip hν
  have hu (j : ℕ) : exp (aperture z j)/2 ∈ Ioc (0:ℝ) 1 :=
    ⟨half_pos (exp_pos _),by linarith only [h.aperture_small j]⟩
  refine hF.mono (.of_forall fun j => ?_) ?_
  · have hm := Retained.Compare.measurable_loss hs (Drift.span_mem j).1 (hu j).1
    exact (continuous_smooth h.alpha hm (hc _ h.power _ (hu j) _ (Drift.span_mem j) 0).1).intervalIntegrable
  filter_upwards [hg] with j hj s
  refine (hc _ h.power _ (hu j) _ (Drift.span_mem j) s).2.trans ?_
  have he := div_le_div_of_nonneg_right
    (rpow_le_rpow (hu j).1.le (half_le_self (exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 3/200)) (Drift.span_mem j).1.le
  have hz := Retained.charge_nonneg hν h.alpha h.power s
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (he.trans (h.tail j)) hC)
    (add_le_add le_rfl (hj s).1) (add_nonneg zero_le_one hz) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
