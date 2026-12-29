module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Geometric iteration over an expanding window

The affine term (n+1+C)B solves the inhomogeneous recurrence.
The residual at the last scale is discounted by (C/(C+1))^N. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter

private theorem discount {C B T ρ : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hr : (C+1)*ρ = C) {N : ℕ} {f : ℕ → ℝ}
    (hend : f N ≤ T)
    (h : ∀ n, n < N → f n ≤ ((n:ℝ)+1)*B+C*(f (n+1)-f n))
    {i : ℕ} (hi : i ≤ N) :
    f i ≤ ((i:ℝ)+1+C)*B + ρ^(N-i)*T := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,pow_zero,one_mul]
    exact hend.trans (le_add_of_nonneg_left (by positivity))
  | of_succ n hn ih =>
    rw [Nat.cast_succ] at ih
    have hmul := mul_le_mul_of_nonneg_left ih hc
    have he : (C+1)*(ρ^(N-n)*T) = C*(ρ^(N-(n+1))*T) := by
      rw [show N-n = (N-(n+1))+1 by omega,pow_succ',← mul_assoc,← mul_assoc,hr,mul_assoc]
    apply le_of_mul_le_mul_left _ (show 0 < C+1 by positivity)
    linarith only [h n hn,hmul,he]

theorem iterate {C : ℝ} (hc : 0 ≤ C) {L : ℝ} (hL : 0 < L) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ D : ℝ, 0 ≤ D ∧
      ∀ V : ℝ, 0 ≤ V → ∀ f : ℕ → ℝ, (∀ n, f n ≤ ((n:ℝ)+1)*V) →
      (∀ n, n < N → f n ≤ ((n:ℝ)+1)*(K+ε*V)+C*(f (n+1)-f n)) →
      f 0 ≤ D+V/L := by
  let ρ := C/(C+1)
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ' : ρ < 1 := (div_lt_one (by positivity : 0 < C+1)).mpr (lt_add_one C)
  have ht := (tendsto_self_mul_const_pow_of_lt_one hρ hρ').add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ')
  rw [zero_add] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds (show 0 < 1/(2*L) by positivity))).exists
  change (N:ℝ)*ρ^N + ρ^N < 1/(2*L) at hN
  let ε := 1/(2*L*(1+C))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨N,ε,hε,fun K hK => ⟨(1+C)*K,by positivity,fun V hV f hf h => ?_⟩⟩
  have hr : (C+1)*ρ = C := mul_div_cancel₀ _ (by positivity : 0 < C+1).ne'
  have hi := discount hc (by positivity : 0 ≤ K+ε*V) hr (hf N) h (Nat.zero_le N)
  rw [Nat.cast_zero,zero_add,Nat.sub_zero] at hi
  have ha : (1+C)*ε = 1/(2*L) := by unfold ε; field_simp
  have hb : ρ^N*((N:ℝ)+1) ≤ 1/(2*L) := by linarith only [hN]
  have hd : V/L = (1/(2*L)+1/(2*L))*V := by field_simp; ring
  rw [hd]
  linarith only [hi,mul_le_mul_of_nonneg_right hb hV,congrArg (fun x => x*V) ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
