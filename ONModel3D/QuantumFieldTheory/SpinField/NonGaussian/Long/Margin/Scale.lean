module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Size

/-! Spend a fixed high moment to obtain any requested loss exponent below one. The same order works at every ancestor depth and all binary gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin

open Filter MeasureTheory Threshold Bridge
open Bridge.Prediction (observedSites mem_observedSites region mem_region)
open Bridge.Chain (flat mag probe damage family)
open Bridge.Chain.Projection (shortage)
open Relative (points duration duration_pos)
open Relative.Probe (frame frame_span lifted_points frame_outside frame_inside points_in points_total)
open Critical (Spacing)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState freeLaw)
open scoped Topology ENNReal Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {a b : ↥Λ} {o z x y : Site}
    {i j d k n L R : ℕ} {ρ c C γ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

def cutoff (γ : ℝ) (d : ℕ) := (2:ℝ)^((1-γ)*d)

theorem order (hg : γ < 1) :
    ∃ k : ℕ, ∀ d b : ℕ, 1 ≤ cutoff γ d ∧ (↑(2^(d-b):ℕ):ℝ) ≤ cutoff γ d ^ (k+1) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (1/(1-γ))
  have h₁ := (div_le_iff₀' (sub_pos.mpr hg)).mp hk
  refine ⟨k,fun d b => ⟨Real.one_le_rpow one_le_two
    (mul_nonneg (sub_nonneg.mpr hg.le) (Nat.cast_nonneg _)),?_⟩⟩
  rw [Nat.cast_pow,Nat.cast_two,cutoff,← Real.rpow_mul_natCast (by norm_num)]
  refine (Height.dyadic_le (Nat.sub_le d b)).trans ?_
  nth_rw 1 [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg (sub_nonneg.mpr hg.le) (Nat.cast_nonneg (α := ℝ) d)]

theorem scaled (γ : ℝ) {b d : ℕ} (hd : b < d) :
    cutoff γ d / (↑(2^(d-b):ℕ):ℝ) = (2:ℝ)^b * (2:ℝ)^(-γ*d) := by
  rw [cutoff,Nat.cast_pow,Nat.cast_two,← Real.rpow_natCast,← Real.rpow_natCast,
    ← Real.rpow_sub (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Nat.cast_sub hd.le]
  ring_nf

theorem adjust {b d : ℕ} (hd : b < d) {x V y : ℝ} (hC : 0 ≤ C) (hv : V ≤ ceiling*x)
    (h : (↑(2^(d-b):ℕ):ℝ) * y ≤ (100+2*C) * cutoff γ d * V) :
    y ≤ ((100+2*C)*ceiling*(2:ℝ)^b)*(2:ℝ)^(-γ*d)*x := by
  have ht : 0 < cutoff γ d := by unfold cutoff; positivity
  refine ((le_div_iff₀' (by positivity : 0 < (↑(2^(d-b):ℕ):ℝ))).mpr h).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ (100+2*C) * cutoff γ d)) (by positivity)).trans_eq ?_
  calc
    _ = (100+2*C)*ceiling*(cutoff γ d / (↑(2^(d-b):ℕ):ℝ))*x := by ring
    _ = _ := by rw [scaled γ hd]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin
end
