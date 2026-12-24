module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Newton
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Projection
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Limit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! On an axis orthogonal to the mean of an ordered phase two separated windows
have a covariance of the order of the Newton kernel. Hence the free distances
cannot grow linearly on this axis, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase QFTInfra.Foundation
open Critical (RealTest)
open Color (amplitude coordinate)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The lengths as scales. -/
def lengthScale (L : ℕ) : Scale := ⟨max (L:ℝ) 1, lt_max_of_lt_right one_pos⟩

theorem lengthScale_val {L : ℕ} (hL : 1 ≤ L) : (lengthScale L).val = L :=
  max_eq_left (Nat.one_le_cast.mpr hL)

theorem tendsto_lengthScale : Tendsto lengthScale atTop atTop :=
  tendsto_Ioi_atTop.mpr (tendsto_atTop_mono (fun L => le_max_left (L:ℝ) 1) tendsto_natCast_atTop_atTop)

/-- A window of a bump function is a finite sum over a box. -/
theorem windowSum_bump (p : SpinSpace N) {L : ℕ} (hL : 1 ≤ L) {ρ : ℝ} (hρ : 0 < ρ) (z : Site)
    (c : Point 2) (hc : ∀ i, c i * L = z i) (σ : SpinConfiguration N) :
    windowSum p (lengthScale L) (bump c hρ) σ = ∑ x ∈ move z (box ⌊ρ * L⌋₊),
      bump c hρ (samplePoint (lengthScale L) x) * coordinate p σ x := by
  have hL0 : (0:ℝ) < L := Nat.cast_pos.mpr hL
  refine tsum_eq_sum fun x hx => ?_
  have h0 : ¬ 0 < bump c hρ (samplePoint (lengthScale L) x) := by
    intro h
    refine hx (Geometry.mem_move_box.mpr fun i => ?_)
    have h1 := (dist_le_pi_dist _ _ i).trans_lt (bump_support h)
    rw [Real.dist_eq, samplePoint, lengthScale_val hL] at h1
    have h2 : |((x i - z i : ℤ) : ℝ)| < ρ * L := by
      have h3 : ((x i - z i : ℤ) : ℝ) = ((x i : ℝ) / L - c i) * L := by
        rw [sub_mul, hc, div_mul_cancel₀ _ hL0.ne']
        push_cast
        ring
      rw [h3, abs_mul, abs_of_pos hL0]
      exact mul_lt_mul_of_pos_right h1 hL0
    have h4 : (((x i - z i).natAbs : ℕ) : ℝ) ≤ ρ * L := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h2.le
    have h5 := Nat.le_floor h4
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h5
  rw [le_antisymm (not_lt.mp h0) (bump_nonneg c hρ _), zero_mul]

theorem tendsto_card_exp {l : ℝ} (hl : 0 < l) :
    Tendsto (fun L : ℕ => (2 * (L:ℝ) + 1) ^ 6 * Real.exp (-(l * L / 4))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ => l * L / 4) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hl).atTop_div_const (by norm_num)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp h1).const_mul ((12 / l) ^ 6)
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun L => by positivity) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL1 : (1:ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have h3 : (2 * (L:ℝ) + 1) ^ 6 ≤ (12 / l) ^ 6 * (l * L / 4) ^ 6 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 6
    rw [show 12 / l * (l * L / 4) = 3 * L by field_simp; ring]
    linarith only [hL1]
  simp only [Function.comp_apply]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

theorem not_apart_transverse (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hm : 0 < spontaneousMagnetization N β) {u : Spin N} (h0 : ⟪u.val, magnetization ν⟫_ℝ = 0)
    (k : Fin 3) {l ρ : ℝ} (hl : 0 < l) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (h : ∀ η : ℝ, 0 < η → ∃ᶠ L : ℕ in atTop, ν.toMeasure.real (close β l u.val k ρ L) ≤ η) :
    False := by
  have hmag : magnetization ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hν.length]; exact hm.ne')
  obtain ⟨e, he, hs⟩ := Frozen.exists_selected (Amplitude.ergodic_of_phase hβ hν) hν.length hmag
  have hue : ⟪u.val, e.val⟫_ℝ = 0 := by
    rw [he, real_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left hm.ne'
  have hp := norm_eq_of_mem_sphere u
  let b : Point 2 := Pi.single k 1
  let f := bump (0 : Point 2) hρ
  let g := bump b hρ
  have hsep : 0 < newtonPair f g := by
    refine newtonPair_pos (bump_nonneg _ _) (bump_nonneg _ _) (bump_center _ hρ) (bump_center b hρ)
      fun x y hx hy hxy => ?_
    have h1 := bump_support hx
    have h2 := bump_support hy
    rw [← hxy] at h2
    have h3 := dist_triangle_left (0 : Point 2) b x
    have h4 : 1 ≤ dist (0 : Point 2) b := by simpa [b] using dist_le_pi_dist (0 : Point 2) b k
    linarith only [h1, h2, h3, h4, hρ']
  obtain ⟨c, C, hc, hC, hw⟩ := exists_window hβ hν hm he hue f g hsep
  let T := 2 * C / c + 1
  have hT : 0 < T := by positivity
  obtain ⟨L, hη, hw, hsmall, hL⟩ := ((h (c / (2 * T)) (by positivity)).and_eventually
    ((tendsto_lengthScale.eventually hw).and (((tendsto_card_exp hl).eventually_lt_const
      (show 0 < c / 4 by positivity)).and (eventually_ge_atTop 1)))).exists
  rw [lengthScale_val hL] at hw
  have hL0 : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hL1 : (1:ℝ) ≤ L := Nat.one_le_cast.mpr hL
  let r := ⌊ρ * L⌋₊
  let A := move 0 (box r)
  let B := move (Pi.single k (L : ℤ)) (box r)
  let F : Site → ℝ := fun x => f (samplePoint (lengthScale L) x)
  let G : Site → ℝ := fun x => g (samplePoint (lengthScale L) x)
  have hF (x : Site) : F x ∈ Set.Icc (0:ℝ) 1 := ⟨bump_nonneg _ hρ _, bump_le_one _ hρ _⟩
  have hG (x : Site) : G x ∈ Set.Icc (0:ℝ) 1 := ⟨bump_nonneg _ hρ _, bump_le_one _ hρ _⟩
  have hW (σ : SpinConfiguration N) : windowSum u.val (lengthScale L) f σ *
      windowSum u.val (lengthScale L) g σ = windows u.val A B F G σ := by
    rw [windows_eq, windowSum_bump u.val hL hρ 0 0 (by simp), windowSum_bump u.val hL hρ
      (Pi.single k (L : ℤ)) b fun i => by
        by_cases hi : i = k
        · subst hi; simp [b]
        · simp [b, Pi.single_eq_of_ne hi]]
  simp only [hW] at hw
  have h1 := hw.1.trans (integral_windows_le hN hβ hν.stationary hν.gibbs hp (fun x => (hF x).1)
    fun x => (hG x).1)
  have h2 := (integral_tested_sq_le (A := A) (B := B) hβ hs u (by rw [real_inner_comm, hue])
    (fun x => (hF x).1) fun x => (hG x).1).trans hw.2
  let S := close β l u.val k ρ L
  have hS : MeasurableSet S := measurableSet_close β l u.val k ρ L
  let t := T * L ^ 5
  have ht : 0 < t := by positivity
  have hcard (z : Site) : ((move z (box r)).card : ℝ) ≤ (2 * L + 1) ^ 3 := by
    have h3 : r ≤ L := Nat.floor_le_of_le (by
      have := mul_le_mul_of_nonneg_right hρ' hL0.le
      linarith only [this, hL0])
    rw [ball_card]
    have h4 : (r:ℝ) ≤ L := Nat.cast_le.mpr h3
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h4]) 3
  have hle {s : ℝ} (hs0 : 0 ≤ s) {σ : SpinConfiguration N}
      (h : ∀ x ∈ A, ∀ y ∈ B, paired β u.val x y σ ≤ s) :
      tested β u.val A B F G σ ≤ (2 * L + 1) ^ 6 * s := by
    refine (tested_le_card hβ.le hp hF hG h).trans (mul_le_mul_of_nonneg_right ?_ hs0)
    refine (mul_le_mul (hcard _) (hcard _) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hi2 : Integrable (fun σ => tested β u.val A B F G σ ^ 2) ν.toMeasure := by
    refine Integrable.of_bound ((measurable_tested β u.val A B F G).pow_const 2).aestronglyMeasurable
      (((2 * L + 1) ^ 6 * 1) ^ 2) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (tested_nonneg hβ.le hp (fun x => (hF x).1) (fun x => (hG x).1) σ)
      (hle zero_le_one fun x _ y _ => (paired_mem hβ.le hp x y σ).2) 2
  have hj1 := hi2.div_const (2 * t)
  have hj2 : Integrable (S.indicator fun _ => t / 2) ν.toMeasure := (integrable_const _).indicator hS
  have hj : Integrable (fun σ => tested β u.val A B F G σ ^ 2 / (2 * t) +
      S.indicator (fun _ => t / 2) σ) ν.toMeasure := hj1.add hj2
  have h3 : ∫ σ, tested β u.val A B F G σ ∂ν.toMeasure ≤ ∫ σ, (tested β u.val A B F G σ ^ 2 / (2 * t) +
      S.indicator (fun _ => t / 2) σ + (2 * L + 1) ^ 6 * Real.exp (-(l * L / 4))) ∂ν.toMeasure := by
    refine integral_mono_ae (integrable_tested hβ.le hp A B F G)
      (hj.add (integrable_const _)) ?_
    filter_upwards [ae_inner hβ.le hν.gibbs hp] with σ hσ
    have h4 : 0 ≤ tested β u.val A B F G σ ^ 2 / (2 * t) := by positivity
    have h5 : 0 ≤ (2 * (L:ℝ) + 1) ^ 6 * Real.exp (-(l * L / 4)) := by positivity
    by_cases hσS : σ ∈ S
    · rw [Set.indicator_of_mem hσS]
      have h6 : tested β u.val A B F G σ ≤ tested β u.val A B F G σ ^ 2 / (2 * t) + t / 2 := by
        have h7 : tested β u.val A B F G σ ^ 2 / (2 * t) + t / 2 - tested β u.val A B F G σ =
            (tested β u.val A B F G σ - t) ^ 2 / (2 * t) := by
          field_simp
          ring
        have h8 : 0 ≤ (tested β u.val A B F G σ - t) ^ 2 / (2 * t) := by positivity
        linarith only [h7, h8]
      linarith only [h5, h6]
    · rw [Set.indicator_of_notMem hσS, add_zero]
      refine le_add_of_nonneg_of_le h4 (hle (Real.exp_pos _).le fun x hx y hy => ?_)
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      refine (paired_le_free hβ.le hp _ _ σ).trans ?_
      have h6 := free_le_of_not_close hβ hσ hσS hx' hy'
      simpa using h6
  rw [integral_add hj (integrable_const _), integral_add hj1 hj2, integral_div,
    integral_indicator_const _ hS, integral_const, probReal_univ, one_smul, smul_eq_mul] at h3
  have h4 : (∫ σ, tested β u.val A B F G σ ^ 2 ∂ν.toMeasure) / (2 * t) ≤ c / 4 * L ^ 5 := by
    refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h5 : c / 4 * L ^ 5 * (2 * t) = (C + c / 2) * L ^ 10 := by
      simp only [t, T]
      field_simp
      norm_num
    rw [h5]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
  have h5 : ν.toMeasure.real S * (t / 2) ≤ c / 4 * L ^ 5 := by
    refine (mul_le_mul_of_nonneg_right hη (by positivity)).trans_eq ?_
    simp only [t]
    field_simp
    ring
  have h6 : (1:ℝ) ≤ L ^ 5 := one_le_pow₀ hL1
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ c / 4 by positivity)
  have h8 := mul_pos hc (pow_pos hL0 5)
  linarith only [h1, h3, h4, h5, h7, h8, hsmall]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
