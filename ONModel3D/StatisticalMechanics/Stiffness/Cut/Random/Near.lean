module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Law
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The probability that the frontier comes close to a given site is the inverse
width of the band, up to a power of the distance and with an exponential weight
of the local slope, continuity/plane-stiffness.md, after (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset MeasureTheory

variable {J M n : ℕ} {T : ℝ} {x : Site}

theorem width_le_tame (a : Label J M) : width a ≤ tame a := by
  unfold width tame
  have h1 : (0:ℝ) < 2 ^ (a.1 : ℕ) := by positivity
  have h2 : (0:ℝ) ≤ (a.1 : ℕ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left h1.le (by linarith only [h2])

theorem steep_le {ξ : Label J M → ℝ} (hT : 0 ≤ T) (h : ξ ∈ calm J M T) (x : Site) (r : ℕ) :
    steep ξ x r ≤ ⌈T⌉₊ + 1 := by
  refine max_le (Nat.le_add_left _ _) (Finset.sup_le fun a _ => Nat.le_succ_of_le
    (Nat.ceil_mono ?_))
  rw [div_le_iff₀ (tame_pos a), mul_comm]
  exact (h a).trans (mul_le_mul_of_nonneg_right (width_le_tame a) hT)

theorem measurable_slope (x : Site) (r : ℕ) (c : ℝ) :
    Measurable fun p : ℝ × (Label J M → ℝ) => Real.exp (c * steep p.2 x r) :=
  Real.measurable_exp.comp (((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp
    ((measurable_steep x r).comp measurable_snd)).const_mul c)

/-- The set of thresholds close to the local height. -/
theorem integral_window_le (c ρ e : ℝ) (hρ : 0 ≤ ρ) (he : 0 ≤ e) (I : Set ℝ) :
    ∫ z in I, (if |c - z| ≤ ρ then e else 0) ≤ 2 * ρ * e := by
  have h (z : ℝ) : (if |c - z| ≤ ρ then e else 0) =
      (Set.Icc (c - ρ) (c + ρ)).indicator (fun _ => e) z := by
    rw [Set.indicator_apply]
    refine if_congr ?_ rfl rfl
    rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
  simp only [h]
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ he
  have h1 : volume.real (Set.Icc (c - ρ) (c + ρ)) = 2 * ρ := by
    rw [Real.volume_real_Icc_of_le (by linarith only [hρ])]
    ring
  rw [← h1]
  exact ENNReal.toReal_mono measure_Icc_lt_top.ne (Measure.restrict_le_self _)

open scoped Classical in
/-- The weighted probability that the frontier is near `x`. -/
theorem integral_near_le (hroom : HasRoom J n T) (j : Fin (J + 1)) (x : Site) :
    ∫ p, (if IsNear (carve n p.1 p.2) x (2 * 2 ^ (j : ℕ)) then
      Real.exp (1200 * steep p.2 x (2 * 2 ^ (j : ℕ) + 1)) else 0) ∂joint J M n T ≤
        20 * slopeCost * (2 ^ (j : ℕ)) ^ 4 := by
  let r := 2 * 2 ^ (j : ℕ) + 1
  let κ (ξ : Label J M → ℝ) : ℝ := steep ξ x r
  have hκ (ξ : Label J M → ℝ) : 0 ≤ κ ξ := Nat.cast_nonneg _
  let q (p : ℝ × (Label J M → ℝ)) : ℝ :=
    if |crest p.2 x - p.1| ≤ 10 * κ p.2 * 2 ^ (j : ℕ) then Real.exp (1200 * κ p.2) else 0
  have hq0 (p : ℝ × (Label J M → ℝ)) : 0 ≤ q p := by
    simp only [q]
    split_ifs
    exacts [Real.exp_nonneg _, le_rfl]
  have hmκ : Measurable κ := (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp
    (measurable_steep x r)
  have hmq : Measurable q := by
    refine Measurable.ite ?_ (measurable_slope x r 1200) measurable_const
    exact measurableSet_le ((((continuous_crest x).measurable.comp measurable_snd).sub
      measurable_fst).abs) (((hmκ.comp measurable_snd).const_mul 10).mul_const _)
  have hiq : Integrable q (joint J M n T) := by
    refine Integrable.of_bound hmq.aestronglyMeasurable
      (Real.exp (1200 * ((⌈T⌉₊ + 1 : ℕ) : ℝ))) ?_
    filter_upwards [ae_joint J M n T] with p hp
    rw [Real.norm_of_nonneg (hq0 p)]
    simp only [q]
    split_ifs
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (steep_le hroom.1 hp.2 x r)) (by norm_num))
    · exact Real.exp_nonneg _
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => ?_) hiq ?_).trans ?_
  · dsimp only [Pi.zero_apply]
    split_ifs
    exacts [Real.exp_nonneg _, le_rfl]
  · filter_upwards [ae_joint J M n T] with p hp
    by_cases h : IsNear (carve n p.1 p.2) x (2 * 2 ^ (j : ℕ))
    · have h1 := (near_carve hroom hp.2 hp.1 h x (self_mem_cell x _)).2.2
      simp only [q]
      rw [ite_eq_left h, ite_eq_left (by exact h1)]
    · rw [ite_eq_right h]
      exact hq0 p
  · rw [joint] at hiq ⊢
    rw [integral_prod_symm _ hiq]
    have hs : Integrable (fun ξ : Label J M → ℝ => 20 * 2 ^ (j : ℕ) * Real.exp (1201 * κ ξ))
        (noise width) := (integrable_steep x r).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ fun ξ => integral_nonneg fun z => hq0 (z, ξ))
      hs.integrableOn (ae_of_all _ fun ξ => ?_)).trans ?_
    · refine (integral_window_le (crest ξ x) (10 * κ ξ * 2 ^ (j : ℕ)) (Real.exp (1200 * κ ξ))
        (mul_nonneg (mul_nonneg (by norm_num) (hκ ξ)) (by positivity)) (Real.exp_nonneg _) _).trans ?_
      have h1 : κ ξ * Real.exp (1200 * κ ξ) ≤ Real.exp (1201 * κ ξ) := by
        rw [show 1201 * κ ξ = κ ξ + 1200 * κ ξ by ring, Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        linarith only [Real.add_one_le_exp (κ ξ)]
      have h2 : (0:ℝ) ≤ 20 * 2 ^ (j : ℕ) := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2
      linarith only [h3]
    · refine (setIntegral_le_integral hs (ae_of_all _ fun ξ => by positivity)).trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (integral_steep_le (J := J) (M := M) j x)
        (by positivity)).trans_eq ?_
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
