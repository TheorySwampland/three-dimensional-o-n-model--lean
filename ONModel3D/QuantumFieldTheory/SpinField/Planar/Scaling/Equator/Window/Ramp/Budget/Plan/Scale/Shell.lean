module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Spend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a shell, normalize by the initial information before paying
the errors of each trial. The lower cutoff permits this even for an
information budget tending to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale

variable {ν : State} {R : ℕ} {N B K J p κ : ℝ} (t : Grid ν R N)
    {U : Finset Site} {c : Site} {e : ℕ → ℝ} {G : t.Ω U → ℕ → Set (t.Stops U)}

theorem shell_power (hj : 1/N^4 ≤ J) (hp : 1 ≤ p) (hp' : 16/p ≤ tolerance t.α) :
    J^(1-1/p) ≤ J * N^(tolerance t.α/4) := by
  have hn := t.size.base
  have hj₀ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have hp₀ := zero_lt_one.trans_le hp
  rw [Real.rpow_sub hj₀,Real.rpow_one,div_eq_mul_inv,← Real.inv_rpow hj₀.le]
  refine mul_le_mul_of_nonneg_left ?_ hj₀.le
  rw [one_div] at hj
  refine (Real.rpow_le_rpow (inv_nonneg.mpr hj₀.le) (inv_le_of_inv_le₀
    (by positivity) hj) (by positivity : (0:ℝ) ≤ 1/p)).trans ?_
  rw [← Real.rpow_natCast_mul hn.le]
  rw [show (16:ℝ)/p = 4 * (4 * (1/p)) by ring] at hp'
  exact Real.rpow_le_rpow_of_exponent_le t.size.one (by push_cast; linarith only [hp'])

theorem shell_unit : 1 ≤ N^(tolerance t.α/4) := by
  apply Real.one_le_rpow t.size.one
  unfold tolerance separation margin
  positivity

theorem shell_normalize (hj : 1/N^4 ≤ J) (hp : 1 ≤ p) (hp' : 16/p ≤ tolerance t.α)
    (hB : 0 ≤ B) (he : ∀ i < t.f, e i ≤ B / N^9 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * J^(1-1/p))
    (i : ℕ) (hi : i < t.f) :
    e i / (J * N^(tolerance t.α/4)) ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * (1+1) := by
  have hn := t.size.base
  have hj₀ : 0 < J := lt_of_lt_of_le (by positivity) hj
  rw [div_le_iff₀ (by positivity),add_mul]
  refine (he i hi).trans (add_le_add ?_ ?_)
  · have ht := hj.trans (le_mul_of_one_le_right hj₀.le t.shell_unit)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [show B / N^4 * (1 / N^4) = B/N^8 by field_simp]
    exact div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ t.size.one
      (by norm_num))
  · have hw := t.whiteCost_nonneg K i
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (by norm_num))
      (t.shell_power hj hp hp') (by positivity) (by positivity)

theorem spend_shell (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 1/N^4 ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    (hp : 1 ≤ p) (hp' : 16/p ≤ tolerance t.α)
    (he : ∀ i < t.f, e i ≤ B / N^9 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * J^(1-1/p))
    (hfail : t.failure U G ≤ N^(-tolerance t.α))
    (hκ : 4 * κ ≤ tolerance t.α)
    (hroom : 4 * spendConstant t.C K B t.J ≤ N^(tolerance t.α/2)) :
    (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e ≤ N^(-κ) * J / 2 := by
  have hN := t.size.base
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have h₀ : 0 ≤ t.failure U G := integral_nonneg fun _ =>
    sum_nonneg fun _ _ => measureReal_nonneg
  have hs := t.spend_bound (e := fun i => e i / (J*N^(tolerance t.α/4)))
    hu hn zero_le_one hk hr hB (t.shell_normalize hj hp hp' hB he) hfail
  have hd := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ J*N^(tolerance t.α/4))
  rw [add_mul,mul_one,show t.spend U (fun i => e i / (J*N^(tolerance t.α/4))) *
      (J*N^(tolerance t.α/4)) = t.spend U e by
        unfold spend
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by dsimp only; rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]] at hd
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hJ.le t.shell_unit) (by positivity)) le_rfl).trans (hd.trans ?_)
  rw [le_div_iff₀ (by norm_num),show spendConstant t.C K B t.J * N^(-tolerance t.α) *
      (1 + 1) * (J * N^(tolerance t.α/4)) * 2 = 4 * spendConstant t.C K B t.J *
        N^(-tolerance t.α) * N^(tolerance t.α/4) * J by ring]
  refine mul_le_mul_of_nonneg_right ?_ hJ.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroom
    (by positivity)) (by positivity)).trans ?_
  rw [← Real.rpow_add hN,← Real.rpow_add hN]
  exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [hκ])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
