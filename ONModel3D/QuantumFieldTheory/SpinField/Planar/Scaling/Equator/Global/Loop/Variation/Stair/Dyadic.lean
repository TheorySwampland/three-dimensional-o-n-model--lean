module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Band
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Below the unit radial block the total unweighted corner integral
pays the full price. On the slope-two staircase the residual factor
decays by one half at each successive step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {B M K β : ℝ}

def dyadic (B : ℝ) (j : ℕ) := B / 2^j

theorem dyadic_valid (hB : 0 < B) : Potential.Aperture (dyadic B) B := by
  refine ⟨fun j => ⟨by unfold dyadic; positivity,div_le_self hB.le
    (one_le_pow₀ one_le_two)⟩,?_,?_⟩
  · intro i j hij
    exact div_le_div_of_nonneg_left hB.le (by positivity) (pow_le_pow_right₀ one_le_two hij)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun _ => div_pos hB (by positivity)⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).const_mul B
  unfold dyadic
  simpa only [one_div,inv_pow,div_eq_mul_inv,mul_zero,one_mul] using h

private theorem mass_price (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hb : β ∈ Ioo 0 (π/2)) :
    mass S β ≤ |stripCeiling S| * β := by
  have h := (one_force hs hf he hK hh (s := 0) le_rfl hb).2
  change oneForce S 0 β = _ at h
  rw [oneForce_zero hf hb] at h
  apply le_of_mul_le_mul_left _ (acute_sine hb)
  rw [h]
  have hs' : 1 - cos β ≤ sin β * β := by
    have h₁ := mul_nonneg (acute_cosine hb).le (sub_nonneg.mpr (cos_le_one β))
    have h₂ := mul_le_mul_of_nonneg_left (sin_le hb.1.le) (acute_sine hb).le
    nlinarith only [h₁,h₂, sin_sq_add_cos_sq β]
  have hj := mul_le_mul_of_nonneg_left hs' (abs_nonneg (stripCeiling S))
  linarith only [hj,mul_le_mul_of_nonneg_right (le_abs_self (stripCeiling S))
    (sub_nonneg.mpr (cos_le_one β)),mul_nonneg (abs_nonneg (stripCeiling S))
    (sub_nonneg.mpr (cos_le_one β))]

private theorem radial_price (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hk : 0 ≤ K) (hh : Step.HalfBound S K)
    (hb : β ∈ Ioo 0 (π/2)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Wedge.radial S a b β ≤ b * (|stripCeiling S| * β) := by
  have hi := integrable_Lo hs.submod hs.site he hk hh (Ioo_subset_Ioc_self hb)
  have ha' : Ioc a b ⊆ Ioi 0 := fun _ h => ha.trans h.1
  have hn := Lo_nonneg hs.submod hs.site he β
  rw [Wedge.radial,intervalIntegral.integral_of_le hab]
  refine (setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (Wedge.integrable_radial hs β ha.le hab))
    ((hi.mono_set ha').const_mul b) measurableSet_Ioc
      (fun x hx => mul_le_mul_of_nonneg_right hx.2 (hn x))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi (.of_forall hn)
    (.of_forall fun _ hx => ha' hx)).trans (mass_price hs hf he hk hh hb)) (ha.le.trans hab)

private theorem piece (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hk : 0 ≤ K) (hh : Step.HalfBound S K)
    (hB : B ∈ Ioc 0 (1/16)) (d s : ℕ) (q : ℤ) (hq : q < 0) :
    band S (dyadic B) (2*s+d) (q+s) ≤ |stripCeiling S| * B * (1/2:ℝ)^s := by
  have hb := (dyadic_valid hB.1).valid (2*s+d)
  have hr : dyadic B (2*s+d) ∈ Ioo 0 (π/2) :=
    ⟨hb.1,by linarith only [hb.2,hB.2,pi_gt_three]⟩
  refine (radial_price hs hf he hk hh hr (by positivity) (increase (q+s))).trans ?_
  have hp : (2:ℝ)^((q+s)+1) ≤ 2^s := by
    rw [← zpow_natCast (2:ℝ) s]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  refine (mul_le_mul_of_nonneg_right hp (mul_nonneg (abs_nonneg _) hb.1.le)).trans ?_
  have he' := div_le_div_of_nonneg_left hB.1.le (by positivity : (0:ℝ) < 2^(2*s))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right (2*s) d))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he' (abs_nonneg (stripCeiling S)))
    (by positivity : (0:ℝ) ≤ 2^s)).trans_eq ?_
  rw [Nat.mul_comm 2 s, pow_mul, one_div,inv_pow,←div_eq_mul_inv]
  field_simp

theorem small (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hk : 0 ≤ K) (hh : Step.HalfBound S K)
    (hB : B ∈ Ioc 0 (1/16)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (q : ℤ), q < 0 → ∀ n : ℕ,
      ∑ s ∈ Finset.range n, band S (dyadic B) (2*s+d) (q+s) ≤ C := by
  have h : 0 ≤ |stripCeiling S| * B := mul_nonneg (abs_nonneg _) hB.1.le
  refine ⟨2 * (|stripCeiling S| * B),mul_nonneg zero_le_two h,fun d q hq n => ?_⟩
  refine (Finset.sum_le_sum fun s _ => piece hs hf he hk hh hB d s q hq).trans ?_
  rw [← Finset.mul_sum,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ h
  have hsum : (∑ s ∈ Finset.range n, (1/2:ℝ)^s) + 2*(1/2:ℝ)^n = 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      linarith only [ih]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(1/2:ℝ)^n)).trans_eq hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
