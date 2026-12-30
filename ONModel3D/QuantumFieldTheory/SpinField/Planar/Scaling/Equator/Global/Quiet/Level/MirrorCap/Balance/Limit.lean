module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Prepared
import Mathlib.Tactic.Ring

/-! The difference of the two relative entropies for a prepared
vector. Cyclicity is required only of the vacuum. Matrix amplification
gives cyclic vectors and the common preparation bounds pass the
relative entropies to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Level.Relative (Slot Regular)
open scoped Topology InnerProductSpace Real

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Slot H K) {M : VonNeumannAlgebra H} {x Ω : H} {a b s : ℝ}
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open Refined.Dual (prepared_tendsto prepared_finite)

theorem other_prepares (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (h : Prepares M.commutant Ω x b)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    Prepares (S.rows M).commutant (reference S Ω) (sample S x Ω s) (8 + 2*|b|) := by
  rw [← S.flip_rows,← flip_reference,← flip_sample]
  exact prepares S.flip hΩ hx h hs

theorem prepared_limit (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (h : Prepares M Ω x a) :
    Tendsto (fun s => relative (S.rows M) (expect (sample S x Ω s)) (expect (reference S Ω)))
      (𝓝[>] 0) (𝓝 (relative M (expect x) (expect Ω) - Real.log (1/2))) := by
  rw [← entry_relative S (prepared_finite hΩ hx h)]
  refine prepared_tendsto (reference_norm S hΩ) ((S.put_norm _ _ _).trans hx)
    (sample_tendsto S x Ω) (A := 8 + 2*|a|) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact ⟨sample_norm S hx hΩ s,prepares S hΩ hx h hs⟩

theorem other_limit (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (h : Prepares M.commutant Ω x b) :
    Tendsto (fun s => relative (S.rows M).commutant (expect (sample S x Ω s))
      (expect (reference S Ω))) (𝓝[>] 0)
      (𝓝 (relative M.commutant (expect x) (expect Ω) - Real.log (1/2))) := by
  simpa only [S.flip_rows,flip_reference,flip_sample] using prepared_limit S.flip hΩ hx h

variable (h : StandardAt M Ω) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (hp : Prepares M Ω x a) (hq : Prepares M.commutant Ω x b) {D : H} {d : ℝ}
    (hd : HasDerivAt (fun t => motion (standard h.1 h.2) t x) D 0)
    (he : ⟪x,D⟫_ℂ = Complex.I * d)

include h hΩ hx hp hq hd he

theorem sample_value (hs : s ∈ Ioc (0:ℝ) 1) :
    relative (S.rows M) (expect (sample S x Ω s)) (expect (reference S Ω)) -
      relative (S.rows M).commutant (expect (sample S x Ω s)) (expect (reference S Ω)) =
      2*π * (scale s ^ 2 * d) := by
  have hv := reference_norm S hΩ
  have hy := sample_norm S hx hΩ s
  have hi := prepared_finite hv hy (prepares S hΩ hx hp hs)
  have hi' := prepared_finite hv hy (other_prepares S hΩ hx hq hs)
  obtain ⟨v,hv₁,hv₂⟩ := lifted_deriv S h hs.1 hd he
  obtain ⟨hk,hk'⟩ := entropy_of_deriv _ hv₁ hv₂
  exact (Relative.balance (regular S h x hs.1) hy hi hi' hk).trans hk'

theorem balance :
    relative M (expect x) (expect Ω) - relative M.commutant (expect x) (expect Ω) = 2*π*d := by
  let L := Relative.slot H
  have hp' := prepared_limit L hΩ hx hp
  have hq' := other_limit L hΩ hx hq
  have hc : Continuous (fun s => 2*π * (scale s ^ 2 * d)) :=
    continuous_const.mul ((scale_continuous.pow 2).mul continuous_const)
  have ht : Tendsto (fun s => 2*π * (scale s ^ 2 * d)) (𝓝[>] 0) (𝓝 (2*π*d)) := by
    simpa only [scale_zero,one_pow,one_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim := tendsto_nhds_unique_of_eventuallyEq (hp'.sub hq') ht (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact sample_value L h hΩ hx hp hq hd he hs)
  rwa [sub_sub_sub_cancel_right] at hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance
