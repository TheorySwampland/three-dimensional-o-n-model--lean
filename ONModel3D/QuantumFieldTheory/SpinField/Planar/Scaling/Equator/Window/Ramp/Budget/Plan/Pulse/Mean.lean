module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Bit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Basic
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Magnetic trial between two arbitrary spin laws

Estimate the linear window by the mean of the single-site squared
increments. The two clipping losses are kept as expectations of the
same high moment under the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Magnetic (Tag)
open StatisticalMechanics.FixedCenter.Large.Cylinder (sq_integral_mul_le)

def mean (μ : Channel.State) (x : Site) (i : Fin 2) :=
  ∫ σ, Channel.signal x σ i ∂μ.toMeasure

def error (μ : Channel.State) (j : Tag) (k : ℕ) :=
  ∫ σ, (4 * ‖Relay.reading j.2.1 j.2.2 σ‖)^(2*(k+1)) ∂μ.toMeasure

def answer (μ : Channel.State) (j : Tag) (i : Fin 2) :=
  ∫ σ, Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i ∂μ.toMeasure

def linear (μ : Channel.State) (j : Tag) (i : Fin 2) :=
  j.2.2 / j.2.1.card * ∑ x ∈ j.2.1, mean μ x i

theorem signal_continuous (x : Site) (i : Fin 2) :
    Continuous fun σ => Channel.signal x σ i :=
  (continuous_apply i).comp (Channel.continuous_signal x)

theorem error_nonneg (μ : Channel.State) (j : Tag) (k : ℕ) :
    0 ≤ error μ j k := integral_nonneg fun _ => by positivity

theorem linear_eq (μ : Channel.State) (j : Tag) (i : Fin 2) :
    linear μ j i = ∫ σ, Relay.reading j.2.1 j.2.2 σ i ∂μ.toMeasure := by
  simp_rw [Relay.reading_apply]
  rw [integral_const_mul]
  unfold linear mean
  congr 1
  exact (integral_finsetSum _ fun x _ =>
    (signal_continuous x i).integrable_of_hasCompactSupport (.of_compactSpace _)).symm

theorem clip_mean (μ : Channel.State) (j : Tag) (k : ℕ) (i : Fin 2) :
    (answer μ j i - linear μ j i)^2 ≤ error μ j k := by
  have hc := Relay.continuous_reading j.2.1 j.2.2
  have hf : Continuous fun σ => Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i :=
    (Relay.continuous_clipped i).comp hc
  have hg : Continuous fun σ => Relay.reading j.2.1 j.2.2 σ i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
  have hq : Continuous fun σ => (4 * ‖Relay.reading j.2.1 j.2.2 σ‖)^(2*(k+1)) :=
    (continuous_const.mul hc.norm).pow _
  rw [answer,linear_eq,← integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine le_trans ?_ (integral_mono (((hf.sub hg).pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hq.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun σ => clip_power _ i k))
  simpa using sq_integral_mul_le (ρ := μ.toMeasure) (hf.sub hg) (continuous_const (y := (1:ℝ)))

theorem linear_difference (μ ν : Channel.State) (j : Tag) :
    (∑ i, (linear μ j i - linear ν j i)^2) ≤
      j.2.2^2 * ∑ x ∈ j.2.1, (∑ i, (mean μ x i - mean ν x i)^2) / (j.2.1.card:ℝ) := by
  have h (i : Fin 2) := average j.2.1 j.2.2 (fun x => mean μ x i - mean ν x i)
  simp only [linear,← mul_sub,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [Finset.sum_div]

theorem bound (μ ν : Channel.State) (j : Tag) (k : ℕ)
    (hμ : ∀ i, |answer μ j i| ≤ 1/4) (hν : ∀ i, |answer ν j i| ≤ 1/4) :
    Substitute.bitCost (answer μ j) (answer ν j) ≤
      12 * (error μ j k + error ν j k) +
      6 * j.2.2^2 * ∑ x ∈ j.2.1, (∑ i, (mean μ x i - mean ν x i)^2) / (j.2.1.card:ℝ) := by
  have hi (i) : (answer μ j i - answer ν j i)^2 ≤
      3 * ((linear μ j i - linear ν j i)^2 + error μ j k + error ν j k) :=
    (three_terms _ _ (linear μ j i) (linear ν j i)).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (clip_mean μ j k i)) (clip_mean ν j k i)) (by norm_num))
  have hs := Finset.sum_le_sum (s := univ) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith only [bit_upper hμ hν,hs,linear_difference μ ν j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
