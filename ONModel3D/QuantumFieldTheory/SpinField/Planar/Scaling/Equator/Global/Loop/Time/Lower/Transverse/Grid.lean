module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Separated samples have no imaginary cross terms in the generator estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter Complex
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {x y : H}

open Finset

variable {n : ℕ} {τ ε d : ℝ}

theorem sum_distance (u : Fin n → H) (he : ∀ i, ‖u i - x‖ ≤ ε) :
    ‖(∑ i, u i) - (n:ℝ) • x‖ ≤ (n:ℝ) * ε := by
  have hh : ∑ _ : Fin n, x = (n:ℝ) • x := by simp [Nat.cast_smul_eq_nsmul]
  rw [← hh,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => he i).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))

theorem sum_form (u : Fin n → H) (t : ℝ)
    (hc : ∀ i, |(inner ℂ (u i) (V t (u i))).im| ≤ ε)
    (hz : ∀ i j, i ≠ j → (inner ℂ (u i) (V t (u j))).im = 0) :
    |(inner ℂ (∑ i, u i) (V t (∑ i, u i))).im| ≤ (n:ℝ) * ε := by
  rw [map_sum,sum_inner,Complex.im_sum]
  simp only [inner_sum,Complex.im_sum]
  have he (i : Fin n) :
      ∑ j, (inner ℂ (u i) (V t (u j))).im = (inner ℂ (u i) (V t (u i))).im :=
    Finset.sum_eq_single_of_mem i (mem_univ i) fun j _ h => hz i j h.symm
  simp_rw [he]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hc i).trans_eq
    (by rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))

variable [CompleteSpace H]

include ha in
theorem row (u : Fin n → H) (hd : 0 < d) (hτ : 0 < τ) (heq : (n:ℝ)*τ=d)
    (hu : ∀ i, ∀ t ∈ Icc 0 τ, ‖V t (u i) - x‖ ≤ ε)
    (hc : ∀ i, ∀ t : ℝ, |t| ≤ τ → |(inner ℂ (u i) (V t (u i))).im| ≤ ε*d/2)
    (hz : ∀ i j, i ≠ j → ∀ t : ℝ, |t| ≤ τ → (inner ℂ (u i) (V t (u j))).im = 0) :
    ∃ a b : H, Velocity V a b ∧ ‖a-x‖ ≤ ε ∧ (inner ℂ a b).im ≤ ε := by
  let v := ∑ i, u i
  refine ⟨_,_,(packet_velocity ha v τ).smul d⁻¹,?_,?_⟩
  · have hm : ∀ t ∈ Icc 0 τ, ‖V t v - (n:ℝ) • x‖ ≤ (n:ℝ)*ε := by
      intro t ht
      rw [show v = ∑ i, u i from rfl,map_sum]
      exact sum_distance _ fun i => hu i t ht
    have h := packet_near ha hτ hm
    rw [smul_smul,mul_comm τ,heq] at h
    rw [show d⁻¹ • packet V v τ - x = d⁻¹ • (packet V v τ - d • x) by
      rw [smul_sub,inv_smul_smul₀ hd.ne'],norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr hd).le).trans_eq ?_
    rw [show (n:ℝ)*ε*τ = d*ε by rw [← heq]; ring,inv_mul_cancel_left₀ hd.ne']
  · have hm (t : ℝ) (ht : |t| ≤ τ) : |(inner ℂ v (V t v)).im| ≤ (n:ℝ) * (ε*d/2) :=
      sum_form u t (fun i => hc i t ht) (fun i j h => hz i j h t ht)
    have h := (le_abs_self _).trans (packet_form ha hτ hm)
    rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right]
    simp only [conj_ofReal,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (inv_pos.mpr hd).le) (inv_pos.mpr hd).le)
    rw [show 2*((n:ℝ)*(ε*d/2))*τ = d*(d*ε) by rw [← heq]; ring,
      inv_mul_cancel_left₀ hd.ne',inv_mul_cancel_left₀ hd.ne']

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
