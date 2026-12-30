module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A successful branch may have arbitrary phases. Read its
diagonal in a reference basis and charge its full mass only up to
the selected rank threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Real MeasureTheory Set Mix Event
open Equator.Prior.Amplitude.Schmidt (layer gibbs)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : VonNeumannAlgebra H} {n : ℕ} {S : Spectrum F (Fin n)} {x : H}
    {V U b : ℝ} {R : ℝ → ℝ}

theorem diagonal (hf : Factor F) (S : Spectrum F (Fin n)) (x : H) :
    factorEntropy x F ≤ ∑ i, negMulLog (S.weights x i) := by
  have h := excess_le hf S x 0
  simp only [excess,mass,Spectrum.weights,Ray.weight,map_zero,norm_zero,zero_pow two_ne_zero,
    add_zero,mul_zero] at h
  simp only [negMulLog,neg_mul,Finset.sum_neg_distrib,Spectrum.weights,Ray.weight]
  linarith only [h]

theorem scale_weight (S : Spectrum F (Fin n)) (x : H) (i : Fin n) :
    ‖x‖^2 * S.weights (direction x) i = S.weights x i := by
  by_cases hx : x = 0
  · simp [hx,Spectrum.weights,Ray.weight]
  have hp := norm_pos_iff.mpr hx
  simp only [Spectrum.weights,Ray.weight,direction,map_smul,norm_smul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hp.le]
  field_simp

def rankTail (r : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin n, if 4*u ≤ log ((i:ℝ)+1) then r i else 0

theorem rankTail_nonneg {r : Fin n → ℝ} (h : ∀ i, 0 ≤ r i) (u : ℝ) :
    0 ≤ rankTail r u := by
  rw [rankTail]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs <;> [exact h i; exact le_rfl]

theorem rankTail_le {r s : Fin n → ℝ} (h : ∀ i, r i ≤ b * s i) (u : ℝ) :
    rankTail r u ≤ b * rankTail s u := by
  rw [rankTail,rankTail,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact h i
  rw [mul_zero]

private theorem scaled (hf : Factor F) (S : Spectrum F (Fin n)) (x : H)
    (hV : 0 ≤ V) (hU : V ≤ U) (hn : log n ≤ 4*U)
    (hR : IntervalIntegrable R volume V U)
    (ht : ∀ u ∈ Icc V U, rankTail (S.weights x) u ≤ R u) :
    entropy F x ≤ ‖x‖^2 * (9*V + exp (-V)) + 8 * ∫ u in V..U, R u := by
  rw [entropy_eq hf]
  by_cases hx : x = 0
  · have hn' : 0 ≤ ∫ u in V..U, R u :=
      intervalIntegral.integral_nonneg hU fun u hu =>
        (rankTail_nonneg (fun i => (S.ray i).weight_nonneg x) u).trans (ht u hu)
    simp only [hx,norm_zero,zero_pow two_ne_zero,zero_mul,zero_add]
    exact mul_nonneg (by norm_num) hn'
  have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  let r := S.weights (direction x)
  have hr (i) : 0 ≤ r i := (S.ray i).weight_nonneg _
  have h₁ : ∑ i, r i = 1 := by rw [show r = S.weights (direction x) from rfl,weights_sum,norm_direction hx,one_pow]
  have hε (i : Fin n) (_ : (i:ℕ) = 0) : 1 - r i ≤ 1 := sub_le_self _ (hr i)
  have h₂ (u : ℝ) (hu : u ∈ Icc V U) : rankTail r u ≤ (‖x‖^2)⁻¹ * R u := by
    rw [inv_mul_eq_div,le_div_iff₀ hp,mul_comm]
    refine le_trans ?_ (ht u hu)
    rw [rankTail,rankTail,Finset.mul_sum]
    simp only [r,mul_ite,scale_weight,mul_zero,le_refl]
  have hl := layer hr h₁ hε hV hU hn (hR.const_mul ((‖x‖^2)⁻¹)) h₂
  rw [intervalIntegral.integral_const_mul] at hl
  have hg := (diagonal hf S (direction x)).trans (gibbs hr h₁ hε hV)
  have he : factorEntropy (direction x) F ≤
      9*V + exp (-V) + 8*((‖x‖^2)⁻¹ * ∫ u in V..U, R u) := by
    linarith only [hg,hl]
  refine (mul_le_mul_of_nonneg_left he hp.le).trans_eq ?_
  rw [mul_add,mul_left_comm (‖x‖^2) 8,mul_inv_cancel_left₀ hp.ne']

theorem weighted (hf : Factor F) (S : Spectrum F (Fin n)) (hb : 0 ≤ b)
    {r : Fin n → ℝ} (hl : ∀ i, S.weights x i ≤ b * r i)
    (hV : 0 ≤ V) (hU : V ≤ U) (hn : log n ≤ 4*U)
    (hR : IntervalIntegrable R volume V U)
    (ht : ∀ u ∈ Icc V U, rankTail r u ≤ R u) :
    entropy F x ≤ ‖x‖^2 * (9*V + exp (-V)) + 8 * (b * ∫ u in V..U, R u) := by
  rw [← intervalIntegral.integral_const_mul]
  exact scaled hf S x hV hU hn (hR.const_mul b) fun u hu =>
    (rankTail_le hl u).trans (mul_le_mul_of_nonneg_left (ht u hu) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
