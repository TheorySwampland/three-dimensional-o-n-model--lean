module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Remainder
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Truncation

/-! Charging the log-density error to the ordinary slopes and the truncated
transport cost, including the large-displacement case of rate.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Set Split Angular Transport
open Heat (truncated regular_truncated)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J t : E → ℝ} {D C τ s ℓ h k : ℝ} {x y d : V → ℝ}
local notation "P" => ((V → ℝ) × (V → ℝ))

/-- Ordinary slope moment over both planes. -/
def ordinaryMoment (u v : E → V) (J : E → ℝ) (d : V → ℝ) (ℓ : ℝ) (z : P) : ℝ :=
  ∑ i, (|slope u v J 0 z.1 i - slope u v J 0 z.2 i| ^ ℓ +
    |slope u v J 0 (d - z.2) i - slope u v J 0 (d - z.1) i| ^ ℓ)

/-- Cost plus the trade against the ordinary slope moment. -/
def allowance (u v : E → V) (J : E → ℝ) (d : V → ℝ)
    (ℓ k h : ℝ) (π : Measure P) : ℝ :=
  k * (∫ z, cost (truncated h) z ∂π) +
  k ^ (1 - ℓ) * (∫ z, ordinaryMoment u v J d ℓ z ∂π) +
  (∫ z, cost (truncated h) z ∂π) / h ^ 2

theorem continuous_ordinaryMoment (hn : Network u v J D) (d : V → ℝ) (hl : 0 ≤ ℓ) :
    Continuous (ordinaryMoment u v J d ℓ) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h := continuous_slope hn 0 i
  exact (((h.comp continuous_fst).sub (h.comp continuous_snd)).abs.rpow_const fun _ => .inr hl).add
    (((h.comp (continuous_const.sub continuous_snd)).sub
      (h.comp (continuous_const.sub continuous_fst))).abs.rpow_const fun _ => .inr hl)

private theorem slope_diff_le (hn : Network u v J D) (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (i : V) :
    |slope u v J 0 x i - slope u v J 0 y i| ≤ D ^ 2 / 2 := by
  rw [abs_le]
  constructor <;> linarith only [slope_nonneg hn 0 hx.1 i, slope_nonneg hn 0 hy.1 i,
    slope_le hn hx i, slope_le hn hy i]

theorem remainder_charge (hn : Network u v J D) (hC : 0 ≤ C) (hd : Box d)
    (hl : 1 ≤ ℓ) (hl' : ℓ ≤ 2) (hk : 1 ≤ k) (hh : 0 < h)
    (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) (he : y ≤ x) :
    remainder u v J d C x y ≤ coefficient D C *
      (k * cost (truncated h) (x, y) + k ^ (1 - ℓ) * ordinaryMoment u v J d ℓ (x, y) +
        cost (truncated h) (x, y) / h ^ 2) := by
  have ht (z : V → ℝ) (hz : z ∈ Icc 0 d) : z ∈ Icc 0 1 := ⟨hz.1, hz.2.trans hd.small⟩
  have hs (z : V → ℝ) (hz : z ∈ Icc 0 d) : d - z ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr hz.2, (sub_le_self d hz.1).trans hd.small⟩
  unfold remainder cost ordinaryMoment
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine one_site hl hl' hk hh hC (sub_nonneg.mpr (he i))
    ((sub_le_self _ (hy.1 i)).trans ((ht x hx).2 i)) (abs_nonneg _) (abs_nonneg _) ?_
  exact (add_le_add (slope_diff_le hn (ht x hx) (ht y hy) i)
    (slope_diff_le hn (hs y hy) (hs x hx) i)).trans_eq (add_halves _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
