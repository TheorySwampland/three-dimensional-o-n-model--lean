module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the local errors, restoration price, exceptional plans and
terminal survivors against one common initial information budget,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Filter Scale

variable {ν : State} {R : ℕ} {N B K J C κ : ℝ} (t : Grid β ν R N)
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
  have hw := Scale.density_pos hν t.α t.size.positive t.outer
  have ha := (hν.axial_pos
    (nearRadius t.r N t.α (step t.J) K (t.height i))).le
  have hn := t.size.base
  unfold whiteCost
  positivity

end

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale

variable {ν : State} {R : ℕ} {N B K J κ : ℝ} (t : Grid β ν R N)
    {U : Finset Site} {c : Site} {e : ℕ → ℝ} {G : t.Ω U → ℕ → Set (t.Stops U)}

private theorem normalize_ratio (hj : 1/N^4 ≤ J) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^9 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) *
        (N^(tolerance t.α/4) * J + 1/N^6)) (i : ℕ) (hi : i < t.f) :
    e i / (N^(tolerance t.α/4) * J) ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * (1+1) := by
  have hn := t.size.base
  have hj₀ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have ht := hj.trans (le_mul_of_one_le_left hj₀.le t.shell_unit)
  rw [div_le_iff₀ (by positivity),add_mul]
  refine (he i hi).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [show B / N^4 * (1 / N^4) = B/N^8 by field_simp]
    exact div_le_div_of_nonneg_left hB (by positivity)
      (pow_le_pow_right₀ t.size.one (by norm_num))
  · rw [mul_assoc _ (1+1),add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ t.size.one (by norm_num : 4 ≤ 6))).trans ht))
      (mul_nonneg hB (t.whiteCost_nonneg K i))

theorem spend_ratio (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 1/N^4 ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^9 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) *
        (N^(tolerance t.α/4) * J + 1/N^6))
    (hfail : t.failure U G ≤ N^(-tolerance t.α))
    (hκ : 4 * κ ≤ tolerance t.α)
    (hroom : 4 * spendConstant t.C K B t.J ≤ N^(tolerance t.α/2)) :
    (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e ≤ N^(-κ) * J / 2 := by
  have hN := t.size.base
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hj
  let D := N^(tolerance t.α/4) * J
  have hD : 0 < D := by unfold D; positivity
  have h₀ : 0 ≤ t.failure U G := integral_nonneg fun _ =>
    sum_nonneg fun _ _ => measureReal_nonneg
  have hs := t.spend_paid (e := fun i => e i / D) hu hn zero_le_one hk hr hB
    (t.normalize_ratio hj hB he) hfail le_rfl
    (by linarith : 4 * (tolerance t.α/4) ≤ tolerance t.α) hroom
  have hd := mul_le_mul_of_nonneg_right hs hD.le
  rw [add_mul,mul_one,show t.spend U (fun i => e i / D) * D = t.spend U e by
    unfold spend
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by dsimp only; rw [mul_assoc,div_mul_cancel₀ _ hD.ne']] at hd
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hJ.le t.shell_unit) (by positivity)) le_rfl).trans (hd.trans ?_)
  rw [show 1 / (N^(tolerance t.α/4))^2 * (1+1) / 4 * D =
    N^(-(tolerance t.α/4)) * J / 2 by
      unfold D
      rw [Real.rpow_neg hN.le]
      field_simp
      ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [hκ])) hJ.le) zero_le_two

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
