module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Square
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The noise of a column on segments of time, positive/single.md, the section on the rows of a
fixed future: the square sum of the projected noise of the segments is paid by the readings at
the ends of the segments and by the drift. The segments may overlap, and the projections
need no relation, because the segments are the coordinates of a direct sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

variable {K : ℕ} {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype B]

theorem add_three_rpow_le {p x y z : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ p ≤ 3 ^ p * (x ^ p + y ^ p + z ^ p) := by
  have h (t : ℝ) (ht : 0 ≤ t) (h₁ : x + y + z ≤ 3 * t) : (x + y + z) ^ p ≤ 3 ^ p * t ^ p := by
    rw [← Real.mul_rpow (by norm_num) ht]
    exact Real.rpow_le_rpow (by positivity) h₁ hp
  have hx' := Real.rpow_nonneg hx p
  have hy' := Real.rpow_nonneg hy p
  have hz' := Real.rpow_nonneg hz p
  have h₃ : (0:ℝ) ≤ 3 ^ p := by positivity
  rcases le_total x y with h₁ | h₁ <;> rcases le_total y z with h₂ | h₂ <;>
    rcases le_total x z with h₄ | h₄
  all_goals first
    | exact (h z hz (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) h₃)
    | exact (h y hy (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) h₃)
    | exact (h x hx (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) h₃)

/-- The increments on the segments, as one vector of the direct sum. -/
def spread (lo hi : B → ℕ) (U : B → E →L[ℝ] E) (d : Fin K → Record K → E) (i : Fin K)
    (ξ : Record K) : PiLp 2 fun _ : B => E :=
  WithLp.toLp 2 fun b => if lo b ≤ i.val ∧ i.val < hi b then U b (d i ξ) else 0

theorem spread_difference {w : Record K → ℝ} {d : Fin K → Record K → E} (hd : Difference w d)
    (lo hi : B → ℕ) (U : B → E →L[ℝ] E) : Difference w (spread lo hi U d) := by
  refine ⟨fun i ξ ξ' h => ?_,fun i ξ => ?_⟩
  · simp only [spread,hd.known i ξ ξ' h]
  · ext b
    have h := congrArg (U b) (hd.centred i ξ)
    rw [map_sum,map_zero] at h
    simp only [spread,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,
      WithLp.ofLp_zero,Pi.zero_apply]
    split_ifs
    · simpa only [map_smul] using h
    · simp

theorem norm_spread (lo hi : B → ℕ) (U : B → E →L[ℝ] E) (d : Fin K → Record K → E) (i : Fin K)
    (ξ : Record K) : ‖spread lo hi U d i ξ‖ ^ 2 =
      ∑ b, if lo b ≤ i.val ∧ i.val < hi b then ‖U b (d i ξ)‖ ^ 2 else 0 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun b _ => ?_
  simp only [spread]
  split_ifs <;> simp

/-- The noise on the segments. -/
theorem segment_le {p : ℝ} (hp : 2 ≤ p) : ∃ C > 0, ∀ (K : ℕ) (E B : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype B] (w : Record K → ℝ) (d D : Fin K → Record K → E)
    (lo hi : B → ℕ) (U : B → E →L[ℝ] E) (r a : Record K → ℝ), (∀ ξ, 0 ≤ w ξ) → Difference w d →
    (∀ ξ, 0 ≤ r ξ) → (∀ ξ, 0 ≤ a ξ) →
    (∀ ξ, ∑ b, ‖U b (∑ i : Fin K with lo b ≤ i.val ∧ i.val < hi b, (d i ξ + D i ξ))‖ ^ 2 ≤ r ξ ^ 2) →
    (∀ ξ, ∑ b, ‖U b (∑ i : Fin K with lo b ≤ i.val ∧ i.val < hi b, D i ξ)‖ ^ 2 ≤ a ξ ^ 2) →
    ∑ ξ, w ξ * (∑ i : Fin K, ∑ b, if lo b ≤ i.val ∧ i.val < hi b then ‖U b (d i ξ)‖ ^ 2 else 0) ^ (p/2) ≤
      C * ∑ ξ, w ξ * (r ξ ^ p + a ξ ^ p) := by
  obtain ⟨C,hC,h⟩ := square_le hp
  refine ⟨C * (2 ^ p * 3 ^ p),by positivity,fun K E B _ _ _ w d D lo hi U r a hw hd hr ha h₁ h₂ => ?_⟩
  have h₃ := h K _ w (spread lo hi U d) hw (spread_difference hd lo hi U)
  simp only [norm_spread] at h₃
  refine h₃.trans ?_
  rw [mul_assoc,mul_sum _ _ (2 ^ p * 3 ^ p : ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ => ?_) hC.le
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw ξ)
  let I (b : B) : Finset (Fin K) := {i | lo b ≤ i.val ∧ i.val < hi b}
  have h₄ : ‖partialSum (spread lo hi U d) K ξ‖ ^ 2 = ∑ b, ‖U b (∑ i ∈ I b, d i ξ)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,partialSum_top]
    refine sum_congr rfl fun b _ => ?_
    congr 2
    rw [WithLp.ofLp_sum,Finset.sum_apply,map_sum,sum_filter]
    rfl
  have h₅ : ‖partialSum (spread lo hi U d) K ξ‖ ^ 2 ≤ (2 * (r ξ + a ξ + 0)) ^ 2 := by
    rw [h₄]
    have h₆ (b : B) : ‖U b (∑ i ∈ I b, d i ξ)‖ ^ 2 ≤
        2 * ‖U b (∑ i ∈ I b, (d i ξ + D i ξ))‖ ^ 2 + 2 * ‖U b (∑ i ∈ I b, D i ξ)‖ ^ 2 := by
      have h₇ : U b (∑ i ∈ I b, d i ξ) = U b (∑ i ∈ I b, (d i ξ + D i ξ)) - U b (∑ i ∈ I b, D i ξ) := by
        rw [sum_add_distrib,map_add,add_sub_cancel_right]
      rw [h₇]
      have h₈ := norm_sub_le (U b (∑ i ∈ I b, (d i ξ + D i ξ))) (U b (∑ i ∈ I b, D i ξ))
      have h₉ := pow_le_pow_left₀ (norm_nonneg _) h₈ 2
      nlinarith [sq_nonneg (‖U b (∑ i ∈ I b, (d i ξ + D i ξ))‖ - ‖U b (∑ i ∈ I b, D i ξ)‖)]
    refine (sum_le_sum fun b _ => h₆ b).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    nlinarith [h₁ ξ,h₂ ξ,mul_nonneg (hr ξ) (ha ξ),sq_nonneg (r ξ),sq_nonneg (a ξ)]
  have h₆ : ‖partialSum (spread lo hi U d) K ξ‖ ≤ 2 * (r ξ + a ξ + 0) :=
    le_of_sq_le_sq h₅ (by linarith [hr ξ,ha ξ])
  have hp0 : 0 ≤ p := by linarith
  refine (Real.rpow_le_rpow (norm_nonneg _) h₆ hp0).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith [hr ξ,ha ξ]),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_three_rpow_le hp0 (hr ξ) (ha ξ) le_rfl).trans_eq ?_)
    (by positivity)
  rw [Real.zero_rpow (by linarith),add_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
