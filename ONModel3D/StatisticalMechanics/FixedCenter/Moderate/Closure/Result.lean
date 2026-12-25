module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Section
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Step
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The recursion between two rotations, and the free cubes at zero
magnetization, from the pressure bound of the easy plane and the exchange of
planes, moderate.md, section 8. The degree of the cubic lattice at coupling
`β` is `6 β`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open Filter PhaseDiagram
open Large (rate side bulkRate RateBounded dvd_side)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- A linear comparison on all large sections passes to the upper limits. -/
theorem bulk_le_of_section {K ρ e t w : ℝ} (hb : RateBounded β i j K) (hρ : 0 < ρ) (ht : 0 < t)
    (ht1 : t ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1)
    (h : ∀ᶠ k in atTop, rate β i j (side k) t ≤ ρ * rate β i j (side k) w + e) :
    bulkRate β i j t ≤ ρ * bulkRate β i j w + e := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hup : ∀ᶠ k in atTop, rate β i j (side k) w < bulkRate β i j w + ε / ρ :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (div_pos hε hρ)) (hb.isBounded hw hw1)
  refine limsup_le_of_le (hb.isCobounded ht ht1) ?_
  filter_upwards [h, hup] with k hk hk'
  have h1 := mul_le_mul_of_nonneg_left hk'.le hρ.le
  rw [mul_add, mul_div_cancel₀ _ hρ.ne'] at h1
  linarith only [hk, h1]

/-- The recursion between two rotations. -/
theorem rateStep (hN : 12 ≤ N.val) (hβ : 0 < β) (hij : i ≠ j) (hP : PressureBound β i j)
    (hE : ExchangeBound N (6 * β)) : RateStep β i j := by
  let p : ℝ := 101/100
  have hp : 0 < p := by norm_num [p]
  obtain ⟨B, hB, hP⟩ := prism_bound hβ.le hP
  obtain ⟨C, hC, hE⟩ := hE p (by norm_num [p])
  let A := B + β + 1
  have hA : 0 < A := by positivity
  have hA1 : 1 ≤ A := le_add_of_nonneg_left (add_pos hB hβ).le
  obtain ⟨t₁, ht₁, h1⟩ := eventually_small (a := 17/100) (c := 1/2) (by norm_num) (by norm_num)
  obtain ⟨t₂, ht₂, h2⟩ := eventually_small (a := 8/23) (c := 1/A) (by norm_num) (by positivity)
  obtain ⟨t₃, ht₃, h3⟩ := eventually_small (a := 83/100) (c := 1/p) (by norm_num) (by positivity)
  refine ⟨p / 6, 17/100, 7/1000, 1000 * p * C * A^(499/500 : ℝ), min (min t₁ t₂) (min t₃ 1),
    by positivity, by norm_num [p], by norm_num, by norm_num, by positivity,
    lt_min (lt_min ht₁ ht₂) (lt_min ht₃ one_pos), fun t ht htt => ?_⟩
  have ht1 : t ≤ 1 := (htt.le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have h1 := h1 t ht (htt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 := h2 t ht (htt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h3 := h3 t ht (htt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hy : 0 < t^(17/100 : ℝ) := Real.rpow_pos_of_pos ht _
  have hpt : p * t ≤ t^(17/100 : ℝ) := by
    have h4 : t = t^(83/100 : ℝ) * t^(17/100 : ℝ) := by
      rw [← Real.rpow_add ht]
      norm_num
    have h5 := (le_div_iff₀ hp).mp h3
    calc
      p * t = t^(83/100 : ℝ) * p * t^(17/100 : ℝ) := by
        nth_rewrite 1 [h4]
        ring
      _ ≤ 1 * t^(17/100 : ℝ) := mul_le_mul_of_nonneg_right h5 hy.le
      _ = _ := one_mul _
  obtain ⟨m, hm1, hm2⟩ := exists_scale (mul_pos hp ht) hpt
  rw [← mul_assoc] at hm1 hm2
  let w := 2^m * p * t
  have hw : 0 < w := hy.trans_le hm1
  have hw1 : w ≤ 1 := hm2.trans (by linarith only [h1])
  refine ⟨w, hm1, hm2, hw1, ?_⟩
  let s := t^(38/23 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hs1 : s ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hs2 : s^(23/19 : ℝ) = t^2 := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_natCast]
    norm_num
  let η := A * t^(8/23 : ℝ)
  have hη0 : t^2 ≤ η := by
    have h4 : t^2 ≤ t^(8/23 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    exact h4.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos ht _).le hA1)
  have hη1 : η ≤ 1 := by
    have h4 := (le_div_iff₀ hA).mp h2
    change A * _ ≤ 1
    linarith only [h4]
  have hsη : B * s^(23/19 : ℝ) + β * t^2 ≤ s * η := by
    have h4 : s * t^(8/23 : ℝ) = t^2 := by
      rw [← Real.rpow_add ht, ← Real.rpow_natCast]
      norm_num
    rw [hs2]
    change _ ≤ s * (A * _)
    rw [mul_left_comm, h4]
    change _ ≤ (B + β + 1) * t^2
    linarith only [sq_nonneg t]
  obtain ⟨q, hq, hP⟩ := hP s hs hs1
  refine bulk_le_of_section (Large.Charge.rateBounded hβ.le hij) (by positivity) ht ht1 hw hw1 ?_
  filter_upwards [dvd_side hq, Large.tendsto_side.eventually (eventually_ge_atTop 2)] with k hk hk2
  have h4 := section_step hβ hN hij hE hp hs ht ht1 hq hP hsη hη0 hη1 m hw1 (side k)
    ((Nat.dvd_mul_left q 2).trans hk) hk2
  change _ ≤ w^2 / 2 * rate β i j (side k) w + C * η * Real.log (2 / η) at h4
  have h5 := error_le hA hC.le hp.le ht ht1 hm1
  change p * (C * η * Real.log (2 / η)) / (3 * w^2) ≤ _ at h5
  refine le_trans ?_ (add_le_add_right h5 _)
  have h6 : (4:ℝ)^m * t^2 * p^2 = w^2 := by
    have h7 : (4:ℝ)^m = (2^m)^2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h7]
    ring
  have h8 : 6 * p * 4^m * (t^2 / 2 * rate β i j (side k) t) =
      3 * w^2 / p * rate β i j (side k) t := by
    rw [← h6]
    field_simp
    ring
  rw [h8] at h4
  have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ p / (3 * w^2))
  have hw0 := hw.ne'
  have h10 : p / (3 * w^2) * (3 * w^2 / p * rate β i j (side k) t) = rate β i j (side k) t := by
    field_simp
  have h11 : p / (3 * w^2) * (w^2 / 2 * rate β i j (side k) w + C * η * Real.log (2 / η)) =
      p / 6 * rate β i j (side k) w + p * (C * η * Real.log (2 / η)) / (3 * w^2) := by
    field_simp
    ring
  rwa [h10, h11] at h9

/-- At zero magnetization the free cubes have the isotropic state as their limit, once
the pressure bound and the exchange are known. -/
theorem free_of_bounds (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hij : i ≠ j) (hP : PressureBound β i j) (hE : ExchangeBound N (6 * β)) :
    IsFreeBoundaryState β (isotropicState N β) :=
  free_of_step hβ hz hij (rateStep hN hβ hij hP hE)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
