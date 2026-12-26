module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Ratio
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Expansion

/-! The zero-order factors are positive even at a zero coupling.
Dividing by these factors preserves the tilt and the arrow law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

variable [Fintype E] {k : Side E → ℝ} {c : Step E m → ℝ}

theorem divisor_pos (hc : 0 ≤ c) : 0 < divisor c := by
  refine prod_pos fun a _ => ?_
  rcases (show 0 ≤ c a from hc a).eq_or_lt with hz | hp
  · rw [← hz, Bessel.I_zero_zero]
    exact one_pos
  · exact Bessel.I_pos hp _

theorem base_nonneg (u v : E → V) (hk : 0 ≤ k) (t : E → ℝ) (n : Flow (Side E)) :
    0 ≤ base u v k t n := Arrow.atom_nonneg _ _ hk _ _

theorem weight_nonneg (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ)
    (n : Flow (Side E)) : 0 ≤ weight u v k c t n :=
  mul_nonneg (base_nonneg u v hk t n) (prod_nonneg fun a _ => Bessel.I_nonneg (hc a) _)

theorem normal_nonneg (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ)
    (n : Flow (Side E)) : 0 ≤ normal u v k c t n := by
  rw [← weight_div]
  exact div_nonneg (weight_nonneg u v hk hc t n) (divisor_pos hc).le

variable [Fintype V]

theorem partition_pos (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    0 < partition u v k c t := div_pos (Z_pos u v hk hc t) (divisor_pos hc)

theorem ratio_eq (u v : E → V) (k : Side E → ℝ) (hc : 0 ≤ c) (t : E → ℝ) :
    ratio u v k c t = partition u v k c t / partition u v k c 0 :=
  (div_div_div_cancel_right₀ (divisor_pos hc).ne' _ _).symm

theorem law_eq (u v : E → V) (k : Side E → ℝ) (hc : 0 ≤ c) (t : E → ℝ)
    (n : Flow (Side E)) : law u v k c t n = weight u v k c t n / Z u v k c t := by
  rw [law, ← weight_div, partition, div_div_div_cancel_right₀ (divisor_pos hc).ne']

theorem law_nonneg (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ)
    (n : Flow (Side E)) : 0 ≤ law u v k c t n :=
  div_nonneg (normal_nonneg u v hk hc t n) (partition_pos u v hk hc t).le

theorem hasSum_law (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    HasSum (law u v k c t) 1 := by
  have h := (hasSum_normal u v k c t).div_const (partition u v k c t)
  rw [div_self (partition_pos u v hk hc t).ne'] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
