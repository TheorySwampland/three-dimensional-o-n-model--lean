module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The logarithmic estimate up to the physical box size

Each comparison is made with respect to the same full state. The
number of steps is small enough that the terminal cube still contains
the observed sites with a macroscopic margin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

/-- The interpolated estimate before invoking the surface energy bound. -/
def Truncated (ν : ProbabilityMeasure (SpinConfiguration 2)) (a c C : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ f, Test r f → ∀ H : ℝ, 0 ≤ H →
    (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
      average r f ≤ C * exp (-(c * (min (r : ℝ) H) ^ a))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β c C D κ x H b : ℝ}
    {r J : ℕ} {f : Observable}

private theorem large_bound (hβ : 0 < β) (hc : 0 < c) (hC : 0 < C)
    (hD : 1 ≤ D) (hgain : C + 1 ≤ c * D ^ 2) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hcost : C * 16 * (32 * D) ^ β * κ ^ (1 + β) ≤ 1 / 2)
    (hb : b ≤ 1) (hb' : b ≤ κ / 2 * log 2)
    (hx : Large β D κ J x) (he : min (r : ℝ) H = x ^ 4)
    (hR : 0 < r) (hf : Test r f)
    (h : ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
      ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
        average k f ≤ faceCost c C r m H + edgeCost β C r g m * average (k - g) f) :
    average r f ≤ (2 * C + 1) * exp (-(b * x ^ power β)) := by
  have hx' : 0 < x := by linarith only [hx.two]
  have hr : x ^ 4 ≤ (r : ℝ) := he.symm.trans_le (min_le_left _ _)
  obtain ⟨N, hN, hNr, hl, hu, hsep⟩ := hx.steps hβ hκ' hr
  obtain ⟨g, m, _, hgr, hfit, hm, hmg, hm', hwidth, h₁, h₂⟩ :=
    choose_boxes hx hD hr hN hNr hsep
  have hc' := edge_contract hβ hC hD hκ hx' hcost hu h₁ h₂
  refine (iterate hf hC.le hfit hc' (fun k hk hk' => h k hk hk' g m hgr hm hmg)).trans ?_
  rw [add_mul, one_mul, mul_assoc]
  apply add_le_add
  · have hp : b * x ^ power β ≤ x ^ 2 := by
      refine (mul_le_of_le_one_left (by positivity) hb).trans ?_
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx.two])
        ((power_lt_one hβ).le.trans one_le_two)
    exact mul_le_mul_of_nonneg_left ((face_contract hc hC hD hgain he hR hm' hwidth).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hp)) hC.le)) zero_le_two
  · exact (tail_contract hl).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hb' (by positivity))))

theorem Step.truncate (h : Step ν β c C J)
    (hβ : 0 < β) (hc : 0 < c) (hC : 0 < C) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ Truncated ν ((1 / 4) * power β) b B := by
  obtain ⟨D, κ, hD, hgain, hκ, hκ', hcost⟩ := choose_cost hβ hc hC
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_large hβ hκ D J)
  let b := min 1 (κ / 2 * log 2)
  have hp : 0 < log 2 := Real.log_pos one_lt_two
  have hb : 0 < b := by unfold b; positivity
  let B := max (2 * C + 1) (exp (b * T ^ power β))
  have hB : 0 < B := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨b, B, hb, hB, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r hstep hR f hf H hH hν
  let x := (min (r : ℝ) H) ^ (1 / 4 : ℝ)
  have hm : 0 ≤ min (r : ℝ) H := le_min (Nat.cast_nonneg _) hH
  have hx : 0 ≤ x := Real.rpow_nonneg hm _
  have he : min (r : ℝ) H = x ^ 4 := by
    unfold x
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hm]
    norm_num
  rw [Real.rpow_mul hm]
  change average r f ≤ B * exp (-(b * x ^ power β))
  by_cases hlarge : T ≤ x
  · exact (large_bound hβ hc hC hD hgain hκ hκ' hcost (min_le_left _ _) (min_le_right _ _)
      (hT x hlarge) he hR hf (hstep f hf H hH hν)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · refine (hf.average_le_one r).trans ?_
    have hle := Real.rpow_le_rpow hx (le_of_not_ge hlarge) (power_pos hβ).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hle hb.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
