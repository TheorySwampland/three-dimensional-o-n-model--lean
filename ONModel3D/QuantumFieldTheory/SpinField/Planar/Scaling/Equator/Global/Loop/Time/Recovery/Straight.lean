module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the table whose sampled arm just covers the requested
test. Its angular loss is small even after division by that arm.
Only the positive core is transferred to the original interval. -/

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

open Probe.Turn (reading)
open Drift (span span_mem)

private theorem match_length (N : ℕ) :
    ∀ᶠ w in 𝓝[>] (0:ℝ), ∃ j : ℕ, N ≤ j ∧ 2*w ≤ span j ∧ span j ≤ exp (1/10)*(2*w) := by
  classical
  filter_upwards [Ioc_mem_nhdsGT (half_pos (span_mem N).1)] with w hw
  have hl := Drift.span_tendsto.mono_right nhdsWithin_le_nhds
  have hex := (hl.eventually_lt_const (mul_pos two_pos hw.1)).exists
  let n := Nat.find hex
  have hn : span n < 2*w := Nat.find_spec hex
  have hi : N < n := by
    by_contra! he
    have hs : span N ≤ span n := exp_le_exp.mpr (by
      linarith only [(Nat.cast_le.mpr he : (n : ℝ) ≤ N)])
    linarith only [hn,hs,hw.2]
  refine ⟨n-1,by omega,le_of_not_gt (Nat.find_min hex (show n-1 < n by omega)),?_⟩
  have he : span (n-1) = exp (1/10) * span n := by
    rw [span,span,← exp_add,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    congr 1
    ring
  exact he.le.trans (mul_le_mul_of_nonneg_left hn.le (exp_pos _).le)

private theorem integrate {f : ℝ → ℝ} {A B D K e : ℝ}
    (hi : IntervalIntegrable f volume 0 1)
    (h : ∀ s ∈ Icc (0:ℝ) 1, A ≤ 2 * (f s + K*e*(1+D+f s)))
    (hf : (∫ s in (0:ℝ)..1, f s) ≤ B*e) (hK : 0 ≤ K) (he : 0 ≤ e) :
    A ≤ 2 * (B*e + K*e*(1+D+B*e)) := by
  have hc : IntervalIntegrable (fun _ => 1+D) volume (0:ℝ) 1 := intervalIntegrable_const
  have hj := (hc.add hi).const_mul (K*e)
  have hv := fixed_window ((hi.add hj).const_mul 2) h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add hc hi,
    intervalIntegral.integral_const,sub_zero,one_smul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add hf
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) (mul_nonneg hK he))) zero_le_two)

theorem Calm.straight (h : Calm (entropy ν) α p z γ t) (hν : IsFreeBoundaryState betaChi ν)
    {L : ℝ} (_hL : 0 < L) :
    ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      reading (entropy ν) L a w (t i) ≤ ε := by
  intro a ha ε he
  obtain ⟨D,_,K,hK,G,hG,hg⟩ := h.strip hν
  obtain ⟨B,_,hb⟩ := hG.upper 0 1 zero_le_one
  have ht := h.rate.const_mul B
  have hu := (ht.add ((h.rate.const_mul K).mul (ht.const_add (1+D)))).const_mul 2
  simp only [mul_zero,zero_mul,add_zero] at hu
  have hp := floor_pos h.alpha 0 L
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hg.and (hG.shifted.and (hb.and (((aperture_tendsto z).eventually_le_const ha).and
      (hu.eventually_le_const (mul_pos hp he))))))
  filter_upwards [match_length N,self_mem_nhdsWithin] with w hw hw'
  obtain ⟨j,hj,hv,hv'⟩ := hw
  obtain ⟨hi,hr,hb',hx,hm⟩ := hN j hj
  filter_upwards [hb'] with i hq
  exact le_of_mul_le_mul_left ((integrate (hr (t i) 0 1)
    (hi a w hx hw' hv hv' L (t i)) hq hK (exp_pos _).le).trans hm) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
