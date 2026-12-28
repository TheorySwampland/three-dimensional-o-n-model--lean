module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the local errors, restoration price, exceptional plans and
terminal survivors against one common initial information budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Filter Scale

def spendConstant (C K B : ℝ) (J : ℕ) :=
  344 + J * B * (1 + 343 * C^3 * (2*K)^2)

theorem eventually_spend {α : ℝ} (ha : 0 < α) (C K B : ℝ) (J : ℕ) :
    ∀ᶠ N : ℝ in atTop, 4 * spendConstant C K B J ≤ N^(tolerance α/2) := by
  have ht : 0 < tolerance α := by unfold tolerance separation margin; positivity
  exact (tendsto_rpow_atTop (half_pos ht)).eventually_ge_atTop _

variable {ν : State} {R : ℕ} {N B K J C κ : ℝ} (t : Grid ν R N)
    {U : Finset Site} {c : Site} {e : ℕ → ℝ} {G : t.Ω U → ℕ → Set (t.Stops U)}

theorem tolerance_bound : tolerance t.α ≤ epsilon t.α ∧
    tolerance t.α ≤ margin t.α/2 ∧ tolerance t.α ≤ 1 := by
  have he := epsilon_le t.stop.pos t.stop.small
  unfold tolerance separation margin epsilon
  unfold epsilon at he
  exact ⟨by linarith only [sq_nonneg t.α],by linarith only [sq_nonneg t.α],
    by linarith only [he,t.stop.small]⟩

theorem spend_error (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hB : 0 ≤ B) :
    t.spend U (fun _ => B / N^4) ≤ t.J * B * N^(-tolerance t.α) := by
  have hp := t.size.base
  have hc := t.block_cube hu hn
  unfold spend
  refine (sum_le_card_nsmul _ _ (B * N^(-tolerance t.α)) ?_).trans ?_
  · intro i hi
    have hv : t.survival i ≤ 1 := by
      rw [← t.firstExit_tail (mem_range.mp hi).le]
      exact measureReal_le_one
    refine (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (Nat.cast_nonneg _) hv).trans hc)
      (by positivity : 0 ≤ B/N^4)).trans ?_
    rw [show N^3 * (B/N^4) = B * N^(-(1:ℝ)) by rw [Real.rpow_neg_one]; field_simp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.size.one
      (neg_le_neg t.tolerance_bound.2.2)) hB
  · rw [card_range,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.stop.index) (by positivity)

theorem spend_local (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 0 ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * (1+J)) :
    t.spend U e ≤ t.J * B * N^(-tolerance t.α) +
      B * (343 * (t.J * allowance t.α t.C K N)) * (1+J) := by
  refine le_trans ?_ (add_le_add (t.spend_error hu hn hB)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (t.restore_price hu hk hr) hB) (by positivity : 0 ≤ 1+J)))
  unfold spend
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  exact (mul_le_mul_of_nonneg_left (he i (mem_range.mp hi))
    (mul_nonneg (Nat.cast_nonneg _) (t.survival_pos i).le)).trans_eq (by unfold survival; ring)

theorem spend_bound (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 0 ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * (1+J))
    (hfail : t.failure U G ≤ N^(-tolerance t.α)) :
    (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e ≤
      spendConstant t.C K B t.J * N^(-tolerance t.α) * (1+J) := by
  have hp := t.size.base
  have hc := t.resolution.growth.constant_pos
  have ht := Real.rpow_le_rpow_of_exponent_le t.size.one (neg_le_neg t.tolerance_bound.1)
  have hs := mul_le_mul_of_nonneg_right (add_le_add hfail
    (mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (343:ℝ)))) hj
  have ha := Real.rpow_le_rpow_of_exponent_le t.size.one (neg_le_neg t.tolerance_bound.2.1)
  have hw := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ B * 343 * t.J * t.C^3 * (2*K)^2 * (1+J))
  have hb := t.spend_local hu hn hj hk hr hB he
  unfold allowance at hb
  unfold spendConstant
  linarith only [hs,hw,hb,Real.rpow_nonneg hp.le (-tolerance t.α),
    show 0 ≤ t.J * B * N^(-tolerance t.α) * J by positivity]

theorem spend_paid (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 0 ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * (1+J))
    (hfail : t.failure U G ≤ N^(-tolerance t.α)) (hc : 1 ≤ C)
    (hκ : 4 * κ ≤ tolerance t.α)
    (hroom : 4 * spendConstant t.C K B t.J ≤ N^(tolerance t.α/2)) :
    (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e ≤ C / (N^κ)^2 * (1+J) / 4 := by
  have hp := t.size.base
  refine (t.spend_bound hu hn hj hk hr hB he hfail).trans ?_
  rw [le_div_iff₀ (by norm_num),mul_right_comm _ (1+J)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_comm _ (4:ℝ),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hroom (by positivity)).trans ?_
  rw [← Real.rpow_add hp,le_div_iff₀' (by positivity),← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp]
  exact (Real.rpow_le_one_of_one_le_of_nonpos t.size.one (by push_cast; linarith only [hκ])).trans hc

theorem whiteCost_nonneg (K : ℝ) (i : ℕ) :
    0 ≤ whiteCost ν R t.r N t.α (step t.J) K (t.height i) := by
  have hν := t.resolution.growth.free
  have hw := density_pos hν t.α t.size.positive t.outer
  have ha := (NonGaussian.Threshold.axial_pos hν
    (nearRadius t.r N t.α (step t.J) K (t.height i))).le
  have hn := t.size.base
  unfold whiteCost
  positivity

theorem spend_power (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 0 ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    {p : ℝ} (hp : 1 ≤ p)
    (he : ∀ i < t.f, e i ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * J^(1-1/p))
    (hfail : t.failure U G ≤ N^(-tolerance t.α)) (hc : 1 ≤ C)
    (hκ : 4 * κ ≤ tolerance t.α)
    (hroom : 4 * spendConstant t.C K B t.J ≤ N^(tolerance t.α/2)) :
    (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e ≤ C / (N^κ)^2 * (1+J) / 4 := by
  have h : J^(1-1/p) ≤ 1 + J := by
    rcases le_total J 1 with h|h
    · exact (Real.rpow_le_one hj h (sub_nonneg.mpr (div_le_one_of_le₀ hp
        (zero_le_one.trans hp)))).trans (le_add_of_nonneg_right hj)
    · exact (Real.rpow_le_self_of_one_le h (sub_le_self _
        (one_div_nonneg.mpr (zero_le_one.trans hp)))).trans (le_add_of_nonneg_left zero_le_one)
  exact t.spend_paid hu hn hj hk hr hB (fun i hi => (he i hi).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (mul_nonneg hB (t.whiteCost_nonneg K i))))) hfail hc hκ hroom

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
