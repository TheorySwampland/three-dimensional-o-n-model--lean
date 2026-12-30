module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From washed logarithmic boxes to the weighted
strong distance. All other boxes are either small enough for the
same covering history or harmless by the weight in the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Meet.Reading (record)
open Filter MeasureTheory Reference
open Real
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : ℕ → Letters A} {n K k M z J a : ℕ} {d x τ N C y v ε γ : ℝ}

def Whole (p q : ℕ → Letters A) (n K M : ℕ) (d C : ℝ) (J : ℕ) : Prop :=
  ∀ R ≤ 8*⌊d^(-(1/30:ℝ))⌋₊, ∃ (N : ℝ) (k : ℕ),
    Cover p q n K (record (p 0) (q 0) (box R)) N (d^(6*(M:ℝ))) 0 0 k ∧
    N ≤ C*(1-log d)^J*(1+(R:ℝ))^3

private theorem length {R : ℕ} {B : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hB : B*x ≤ 1) (hR : (1+(R:ℝ))^4*x < 1) (hN : N ≤ B*(1+(R:ℝ))^3) :
    N*x^7 ≤ 1 := by
  have hh := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ 1+(R:ℝ) by simp) (show 3 ≤ (4:ℕ) by decide)) hx.le).trans hR.le
  calc
    _ ≤ B*(1+(R:ℝ))^3*x^7 := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = (B*x)*(((1+(R:ℝ))^3*x)*x^5) := by ring
    _ ≤ ((1+(R:ℝ))^3*x)*x^5 := mul_le_of_le_one_left (by positivity) hB
    _ ≤ x^5 := mul_le_of_le_one_left (by positivity) hh
    _ ≤ 1 := pow_le_one₀ hx.le hx'

private theorem radius {R : ℕ} (hd : 0 < d) (hd' : d ≤ 1) (hτ : τ ≤ 1/4)
    (hR : (1+(R:ℝ))^4*d^(τ/32) < 1) : R ≤ 8*⌊d^(-(1/30:ℝ))⌋₊ := by
  have hb : (R:ℝ) ≤ (1+(R:ℝ))^4 := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    exact le_self_pow₀ (by simp) (by decide)
  refine le_trans (Nat.le_floor ?_) (Nat.le_mul_of_pos_left _ (by decide))
  refine le_trans ?_ (rpow_le_rpow_of_exponent_ge hd hd' (show -(1/30) ≤ -(τ/32) by
    linarith only [hτ]))
  rw [rpow_neg hd.le,← one_div,le_div_iff₀ (rpow_pos_of_pos hd _)]
  exact (mul_le_mul_of_nonneg_right hb (rpow_nonneg hd.le _)).trans hR.le

theorem distance_bound (C : ℝ) (J : ℕ) (hk : 2 ≤ k) (hτ : 0 < τ) (hτ' : τ ≤ 1/4)
    (hM : 4*k+16 ≤ M) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ (p q : ℕ → Letters A) (n K : ℕ),
      Whole p q n K M d C J →
      (∀ i ≤ K, badMass (record (p i) (q i) (box n)) (d^τ) ≤ d^(2*M)) →
      distance k 4 (p 0) (q 0) ≤ d^(τ/32) := by
  have ht : 0 < τ/32 := by positivity
  have hz : Tendsto (fun d : ℝ => d^(τ/32)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_rpow ht.ne'] using h₀.rpow_const (Or.inr ht.le)
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_log C J ht
  filter_upwards [Trace.close_to_zero hδ,hz.eventually_le_const
    (by norm_num : (0:ℝ) < 1/40)] with d hd hx' p q n K hw hb
  have hd' := hd.2.le.trans hδ'
  let x := d^(τ/32)
  have hx : 0 < x := rpow_pos_of_pos hd.1 _
  have hx₁ : x ≤ 1 := hx'.trans (by norm_num)
  have hp : d^M ≤ x^(4*k+16) := by
    refine (pow_le_pow_of_le_one hd.1.le hd' hM).trans ?_
    refine pow_le_pow_left₀ hd.1.le ?_ _
    exact (rpow_one d).symm.trans_le
      (rpow_le_rpow_of_exponent_ge hd.1 hd' (by linarith only [hτ'] : τ/32 ≤ 1))
  have hs : d^(τ/2) ≤ x^12 := by
    rw [show x = d^(τ/32) from rfl,← rpow_mul_natCast hd.1.le]
    exact rpow_le_rpow_of_exponent_ge hd.1 hd' (by norm_num; linarith only [hτ])
  refine Gain.initial hx (hx'.trans (by norm_num)) hk _ _ fun R hR => ?_
  obtain ⟨N,z,hc,hN⟩ := hw R (radius hd.1 hd' hτ' hR)
  exact covered hd.1 hd' hx hx' hk (by omega : 1 ≤ M) hτ' hs hp
    (length hx hx₁ (h d hd.1 hd.2.le) hR hN) hc hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
