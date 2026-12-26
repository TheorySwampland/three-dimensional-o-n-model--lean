module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Increment
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Real.Pi.Bounds

/-! A dual form of the angular subdivision. An intermediate potential is the
largest translated initial test, penalized by the fourth power of displacement.
The penalty decreases fast enough to pay for the first-order term at each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open Real

/-- Coefficient of the displacement penalty. -/
def price (t : ℝ) := (2 - t / 2) ^ 4

theorem price_nonneg (t : ℝ) : 0 ≤ price t := by unfold price; positivity

theorem price_le {t : ℝ} (ht : t ∈ Set.Icc 0 (π/2)) : price t ≤ 16 := by
  have h1 : 0 ≤ 2 - t / 2 := by linarith [ht.2, pi_lt_four]
  exact (pow_le_pow_left₀ h1 (show 2 - t / 2 ≤ 2 by linarith [ht.1]) 4).trans_eq (by norm_num)

theorem one_le_price {t : ℝ} (ht : t ≤ π/2) : 1 ≤ price t :=
  one_le_pow₀ (show 1 ≤ 2 - t / 2 by linarith [pi_lt_four])

theorem price_step {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (he : t+h ≤ π/2) :
    price (t+h) * (1+h) ≤ price t := by
  let b := 2 - (t+h) / 2
  have hb : 0 ≤ b := by unfold b; linarith [pi_lt_four]
  have hu : 0 ≤ 2 - b := by unfold b; linarith
  have hp : 0 ≤ b ^ 3 * h * (2 - b) + 6 * b ^ 2 * (h / 2) ^ 2 +
      4 * b * (h / 2) ^ 3 + (h / 2) ^ 4 := by positivity
  change b ^ 4 * (1+h) ≤ (2 - t/2) ^ 4
  rw [show 2 - t/2 = b + h/2 by unfold b; ring]
  linarith only [hp]

variable {V : Type} [Fintype V] {d : V → ℝ} {f g : (V → ℝ) → ℝ}

def penalty (a y : V → ℝ) : ℝ := ∑ i, (a i - y i) ^ 4

theorem penalty_nonneg (a y : V → ℝ) : 0 ≤ penalty a y :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem continuous_penalty (a : V → ℝ) : Continuous (penalty a) := by
  unfold penalty
  fun_prop

def envelope (d : V → ℝ) (f : (V → ℝ) → ℝ) (t : ℝ) (y : V → ℝ) : ℝ :=
  sSup ((fun a => f a - price t * penalty a y) '' Set.Icc 0 d)

theorem continuous_envelope (d : V → ℝ) (hf : Continuous f) (t : ℝ) :
    Continuous (envelope d f t) := by
  refine isCompact_Icc.continuous_sSup (f := fun y a => f a - price t * penalty a y) ?_
  change Continuous (fun p : (V → ℝ) × (V → ℝ) => f p.2 - price t * penalty p.2 p.1)
  unfold penalty
  fun_prop

theorem envelope_attained (hd : 0 ≤ d) (hf : Continuous f) (t : ℝ) (y : V → ℝ) :
    ∃ a ∈ Set.Icc 0 d, envelope d f t y = f a - price t * penalty a y := by
  apply isCompact_Icc.exists_sSup_image_eq (Set.nonempty_Icc.mpr hd)
  unfold penalty
  exact Continuous.continuousOn (by fun_prop)

theorem le_envelope (hf : Continuous f) (t : ℝ) (y : V → ℝ) {a : V → ℝ}
    (ha : a ∈ Set.Icc 0 d) : f a - price t * penalty a y ≤ envelope d f t y := by
  have hc : Continuous fun a => f a - price t * penalty a y := by unfold penalty; fun_prop
  exact le_csSup (isCompact_Icc.image hc).bddAbove (Set.mem_image_of_mem _ ha)

theorem le_envelope_zero (hf : Continuous f) {y : V → ℝ} (hy : y ∈ Set.Icc 0 d) :
    f y ≤ envelope d f 0 y := by
  simpa [penalty] using le_envelope hf 0 y hy

theorem envelope_end_le (hf : Continuous f)
    (hfg : ∀ a ∈ Set.Icc 0 d, ∀ b ∈ Set.Icc 0 d, f a - g b ≤ ∑ i, (a i - b i)^4)
    {y : V → ℝ} (hy : y ∈ Set.Icc 0 d) :
    envelope d f (π/2) y ≤ g y := by
  obtain ⟨a, ha, he⟩ := envelope_attained (hy.1.trans hy.2) hf (π/2) y
  rw [he, sub_le_comm]
  exact (hfg a ha y hy).trans (le_mul_of_one_le_left (penalty_nonneg a y) (one_le_price le_rfl))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
