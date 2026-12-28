module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Delay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The failure of the labels can be witnessed simultaneously. For
each record the same unbounded set of periodic volumes works at every
admissible inner scale and every requested strength. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (slidingConstant slidingConstant_pos)
open Weak (level)
open Weak.Lower (portion portion_pos allowance allowance_pos)
open Weak.Choose (width)
open Jump (discount)

variable {P : Side} {l L B s t : ℕ} {δ a c ξ K : ℝ}

theorem Witness.not_uniform (h : Witness P l s K) : ¬ Uniform P K l s := by
  rintro he
  obtain ⟨o,S,hS,q,hq,y,hy,_,b,hb,u,hu,hu',f,hf,hf',hcap,hh⟩ := h
  exact hh.not_ge (he o S hS q hq y hy b hb u hu hu' f hf hf' hcap)

namespace Delay

theorem payment {d H : ℝ} (hr : Record l s δ) (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (ht : 1 ≤ t) (hts : t ≤ s)
    (hcost : 4 / allowance c * ((s:ℝ)/t)^6 < price l s)
    (hgain : 4 * discount c d ξ H L < ((s:ℝ)/t)^(1/6:ℝ)) :
    Jump.ceiling c d ξ H (2 * price l t) L s t ≤ (price l s+1)/2 := by
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr hr.pos
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hp := price_ge hl t
  have hd : price l t ≤ price l s := (hr.before t ht hts).trans
    (mul_le_of_le_one_left (zero_le_one.trans hr.high.le)
      (Real.rpow_le_one (by positivity) ((div_le_one hs).mpr (Nat.cast_le.mpr hts)) hδ))
  rw [Jump.ceiling,max_le_iff]
  refine ⟨?_,?_⟩
  · rw [show 2 / allowance c * ((s:ℝ)/t)^6 = (4 / allowance c * ((s:ℝ)/t)^6)/2 by ring]
    exact div_le_div_of_nonneg_right (hcost.le.trans (le_add_of_nonneg_right zero_le_one))
      zero_le_two
  have he := (div_lt_one (Real.rpow_pos_of_pos (div_pos hs ht') _)).mpr hgain
  rw [Real.rpow_neg (by positivity)]
  refine le_trans (le_of_eq ?_)
    ((mul_le_of_le_one_left (by positivity : 0 ≤ price l t/2) he.le).trans ?_)
  · ring
  linarith only [hd]

end Delay

theorem joint_gaps (hδ : 0 < δ) (ha : 12*a ≤ δ)
    (hl : 4 ≤ l) (hL : 6 ≤ L) (hl' : l < L) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B)
    (hc : 0 < c)
    (he : ∀ t : ℕ, 1 ≤ t → 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤
      c/2 * level betaChi t^2)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (H : ℕ → ℝ) (hH : ∀ k, 0 < H k) :
    ∃ d : ℕ → ℕ, ∀ᶠ s : ℕ in atTop, Record l s δ →
      ∃ᶠ P : Side in atTop, Witness P l s ((price l s+1)/2) ∧
      ∀ k j : ℕ,
      j+d k ≤ Nat.log 2 s → ((Nat.log 2 s - j : ℕ) : ℝ) ≤ a * (Nat.log 2 s : ℝ) →
      Remote.Inner betaChi c (2^j) →
      ¬ Labels P ξ (H k) s (2^j) l L B := by
  obtain ⟨M,hw,hb,hsep⟩ := Delay.separation hl hB L
  choose d _hpos hd using fun k =>
    Delay.cutoff M (4 * discount (portion B) (Remote.factor c) ξ (H k) L)
  have hl₁ : 1 ≤ l := by omega
  have hp := allowance_pos (portion_pos (show 1 ≤ B by omega))
  refine ⟨d,?_⟩
  filter_upwards [Delay.budget hl₁ hδ ha (by positivity : 0 ≤ 4 / allowance (portion B))]
    with s hs hr
  have ht : ∀ᶠ P : Side in atTop, ∀ t ∈ Finset.Icc 1 s, Uniform P (2*price l t) l t :=
    (eventually_all_finset _).mpr fun t _ => twice hl₁ t
  refine ((half_witness hl₁ hr.high).and_eventually (ht.and ((eventual_full s).and
    (Susceptibility.Kernel.tendsto_side.eventually
      (eventually_gt_atTop (2*(4*s))))))).mono ?_
  rintro P ⟨hv,hp',hfull,hP⟩
  refine ⟨hv,?_⟩
  intro k j hj hgap hi hlabels
  obtain ⟨hm,hfar⟩ := hd k s j hr.pos hj
  have ht' : 1 ≤ 2^j := one_le_pow₀ one_le_two
  have hbt := (Nat.mul_le_mul_right _ hb).trans hm
  have hjs : 2^j ≤ s := (Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans hbt
  have hK := price_ge hl₁ (2^j)
  have hg := jump ht' hL hl hl' ((Nat.mul_le_mul_right _ hw).trans hm)
    hB hC hbt hi hc (he _ ht') (hH k) (by positivity : 0 ≤ 2 * price l (2^j))
    hξ hu (hsep s _ (hr.weaken hδ.le) ht' hm) hP hfull hlabels
    (hp' _ (Finset.mem_Icc.mpr ⟨ht',hjs⟩))
  exact hv.not_uniform (hg.mono
    (Delay.payment hr hl₁ hδ.le ht' hjs (hs hr j (by omega) hgap) hfar))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
