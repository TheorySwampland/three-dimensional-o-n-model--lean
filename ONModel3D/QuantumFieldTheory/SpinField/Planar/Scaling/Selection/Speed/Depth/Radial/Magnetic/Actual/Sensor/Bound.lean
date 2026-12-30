module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed discount covers all rows of the moving detector,
independently of the temporal and spatial cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset MeasureTheory Reference
open Meet.Reading (positive Hilbert record project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (mixtureMoment)
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier (canon energy Decays layer_size)
open scoped Classical Topology
open NonGaussian Real
open Chain.Scale.Report.Gain.Carrier.Feedback (energy_bound)
open Chain.Scale.Report.Gain.Carrier.Recursion (tendsto_of_columns)

theorem columns {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
    {Y : (I → ℝ) →L[ℝ] X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖Y (Pi.single i 1)‖ ≤ C) : ‖Y‖ ≤ Fintype.card I * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have he : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul univ _ (C * ‖x‖) fun i _ => ?_).trans_eq ?_)
  · rw [map_smul,norm_smul,mul_comm]
    exact mul_le_mul (h i) (norm_le_pi_norm x i) (norm_nonneg _) hC
  · rw [card_univ,nsmul_eq_mul,mul_assoc]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ω d C : ℝ} {L₀ k m : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {N s T b a j : ℕ} {U : Channel (width m) A} {κ ε δ B : ℝ} {p q : ℕ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (hN : D.sites ⊆ box N)
    {I : Type} [Fintype I] {K : ℕ} {u : ℝ}
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (hs : N ≤ s) (L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j))

def factor (I : Type) [Fintype I] (C B : ℝ) : ℝ :=
  Fintype.card I * (C * (1+(N:ℝ))^4 * B * weight D hN)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [NormedSpace ℝ X] in
theorem factor_nonneg (I : Type) [Fintype I] (hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ factor D hN I C B := by
  have := weight_nonneg D hN
  unfold factor
  positivity

theorem Estimate.row_bound (h : Estimate ν η L₀ k m ω d C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (hu' : 0 ≤ u)
    (hT : T ≤ K) (hn : T+2*N+4 ≤ s)
    (P : Interval ν hc κ ε L₀ T b a δ p (fun i => q (K+i)))
    (hh : ∀ j < T, Homogeneous (q (K+j)))
    (hL : ∀ t ≤ 2*K, ∀ i < t, ∀ x : I, Decays (q t) (2*k) d (B * exp (-(u*((t:ℝ)-i))))
      (canon (positive (hq t) hκ) (L i t (Pi.single x 1)))) (j : ℕ) (l : ℕ) (hl : l < j+K) :
    ‖row hc hκ hq hs D hN K T L j l‖ ≤
      factor D hN I C B * exp (-(min ω u * j)) * exp (-(min ω u * l)) := by
  have hw := weight_nonneg D hN
  by_cases hj : j < T
  · unfold factor
    rw [mul_assoc (Fintype.card I : ℝ),mul_assoc (Fintype.card I : ℝ)]
    refine columns (by positivity) fun x => ?_
    rw [row_apply _ _ _ _ _ _ _ _ _ hj]
    have hv := h.vector_bound D hN hc hκ P hs hu hm hε hj (by omega) (by omega) (by omega)
      (hh j hj) (hL (K+j) (by omega) (K+j-1-l) (by omega) x)
    have h₁ : exp (-(ω*j)) ≤ exp (-(min ω u*j)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
    have h₂ : exp (-(u*(((K+j:ℕ):ℝ)-(K+j-1-l:ℕ)))) ≤ exp (-(min ω u*l)) := by
      have : (l:ℝ) ≤ ((K+j:ℕ):ℝ)-(K+j-1-l:ℕ) := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (show l + (K+j-1-l) ≤ K+j by omega)
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul (min_le_right _ _) this (by positivity) hu'))
    refine hv.trans (le_trans (b := C * (1+(N:ℝ))^4 * exp (-(min ω u * j)) *
      (B * exp (-(min ω u * l))) * weight D hN) ?_ (le_of_eq ?_))
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (mul_le_mul_of_nonneg_left h₂ hB) (by positivity) (by positivity)) hw
    · ring
  · rw [row,ite_eq_right hj,norm_zero]
    exact mul_nonneg (mul_nonneg (factor_nonneg D hN I hC hB) (Real.exp_pos _).le)
      (Real.exp_pos _).le

variable {σ : Type*} {l : Filter σ} {W R S : σ → ℕ} {Q : σ → ℕ → Letters A}
    (hl : ∀ t i, Lower (Q t i) κ) (hs' : ∀ t, N ≤ S t)
    (V : ∀ t, ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (Q t j))
    {H : ℕ → ℕ → (I → ℝ) →L[ℝ] X}

theorem Estimate.kernel (h : Estimate ν η L₀ k m ω d C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (hu' : 0 ≤ u)
    (hW : Tendsto W l atTop) (hR : Tendsto R l atTop)
    (hn : ∀ᶠ t in l, R t ≤ W t ∧ R t+2*N+4 ≤ S t)
    (hP : ∀ᶠ t in l, ∃ (p : ℕ → Letters A) (b a : ℕ) (δ : ℝ),
      Interval ν hc κ ε L₀ (R t) b a δ p (fun i => Q t (W t+i)))
    (hh : ∀ᶠ t in l, ∀ j < R t, Homogeneous (Q t (W t+j)))
    (hL : ∀ᶠ t in l, ∀ j ≤ 2*W t, ∀ i < j, ∀ x : I, Decays (Q t j) (2*k) d
      (B * exp (-(u*((j:ℝ)-i)))) (canon (positive (hl t j) hκ) (V t i j (Pi.single x 1))))
    (ht : ∀ j k x, Tendsto (fun t =>
      vector hc hκ (fun i => hl t (W t+i)) (hs' t) D hN j
        (canon (positive (hl t (W t+j)) hκ) (V t (W t+j-1-k) (W t+j) (Pi.single x 1))))
      l (𝓝 (H j k (Pi.single x 1)))) :
    Kernel l W (fun t => row hc hκ (hl t) (hs' t) D hN (W t) (R t) (V t)) H
      (min ω u) (factor D hN I C B) := by
  refine ⟨hW,factor_nonneg D hN I hC hB,fun j k => tendsto_of_columns fun x => ?_,?_⟩
  · refine (ht j k x).congr' ?_
    filter_upwards [hR.eventually_gt_atTop j] with t hj
    rw [row_apply _ _ _ _ _ _ _ _ _ hj]
  · filter_upwards [hn,hP,hh,hL] with t h₁ h₂ h₃ h₄ j _ k hk
    obtain ⟨_,_,_,_,h₂⟩ := h₂
    exact h.row_bound D hN hc hκ (hl t) (hs' t) (V t) hC hB hu hm hε hu' h₁.1 h₁.2
      h₂ h₃ h₄ j k hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
