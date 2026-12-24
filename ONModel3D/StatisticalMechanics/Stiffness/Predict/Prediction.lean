module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Given
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Axis
import Mathlib.Tactic

/-! Predictions of the spins on an axis without field, continuity/predict-ward.md,
(1). The mean conditional covariance is at most the weight of the open paths
which avoid the observed set, so two predictions have a nonnegative pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (prior mean covariance partition)
open Markov (spins rest core off vectors)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {S : Finset V} {e : SpinSpace N}

/-- The coordinate of the spin at `x` on the axis `e`. -/
def coord (e : SpinSpace N) (x : V) (σ : V → Spin N) : ℝ := ⟪e, (σ x).val⟫_ℝ

omit [Fintype V] [DecidableEq V] in
theorem continuous_coord (e : SpinSpace N) (x : V) : Continuous (coord e x) :=
  continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))

omit [Fintype V] [DecidableEq V] in
theorem abs_coord_le (e : SpinSpace N) (x : V) (σ : V → Spin N) : |coord e x σ| ≤ ‖e‖ := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_eq_of_mem_sphere, mul_one]

omit [Fintype V] [DecidableEq V] in
theorem coord_dependsOn (e : SpinSpace N) {x : V} (hx : x ∈ S) :
    DependsOn (coord e x) (S : Set V) := fun σ τ he => by
  rw [coord, coord, he x (Finset.mem_coe.mpr hx)]

omit [DecidableEq V] in
theorem integral_spins (F : (V → Spin N) → ℝ) :
    ∫ σ, F σ * Real.exp (spins J h σ) ∂prior V N = vacuum J h 1 * mean (spins J h) F := by
  rw [vacuum_one, mean, energyOf_eq_spins,
    mul_div_cancel₀ _ (LeeYang.partition_pos (Markov.continuous_spins J h)).ne']

/-- The mean conditional covariance of two spins in arbitrary real fields is at
most the weight of the open paths which avoid the observed set. -/
theorem abs_pairing_sub_overlap_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (S : Finset V) (u w : SpinSpace N) (i j : V) :
    |mean (spins J h) (fun σ => coord u i σ * coord w j σ) -
      overlap J h S (coord u i) (coord w j)| ≤ ‖u‖ * ‖w‖ * avoidKernel J h S i j := by
  have cu := continuous_coord u i
  have cw := continuous_coord w j
  have h0 : 0 ≤ ‖u‖ * ‖w‖ * avoidKernel J h S i j :=
    mul_nonneg (by positivity) (avoidKernel_nonneg hJ0 i j)
  by_cases hi : i ∈ S
  · have h1 : overlap J h S (coord u i) (coord w j) =
        mean (spins J h) fun σ => coord u i σ * coord w j σ := by
      rw [overlap_eq cu cw]
      simp only [given_of_dependsOn (coord_dependsOn u hi)]
    rwa [h1, sub_self, abs_zero]
  by_cases hj : j ∈ S
  · have h1 : overlap J h S (coord u i) (coord w j) =
        mean (spins J h) fun σ => coord u i σ * coord w j σ := by
      rw [overlap]
      simp only [given_of_dependsOn (coord_dependsOn w hj)]
      exact mean_given_mul cw (coord_dependsOn w hj) cu
    rwa [h1, sub_self, abs_zero]
  have hZ : 0 < vacuum J h 1 := vacuum_pos fun _ => one_ne_zero
  let M (ξ : V → Spin N) : ℝ := Markov.moment J h S (fun _ => 1) ξ
  have hM (ξ) : 0 < M ξ := Markov.moment_one_pos J h S ξ
  let D (ξ : V → Spin N) : ℝ := covariance (spins (off J (S : Set V)) (rest J h S (vectors ξ)))
    (coord u i) (coord w j)
  have hD (ξ) : |D ξ| ≤ ‖u‖ * ‖w‖ *
      openKernel (off J (S : Set V)) (rest J h S (vectors ξ)) i j :=
    covariance_le (h := rest J h S (vectors ξ))
      (fun x y => by simp only [off, hJ x y, or_comm]) (Markov.off_nonneg hJ0 _) i j u w
  have hr {k : V} (hk : k ∉ S) (v : SpinSpace N) (η ξ : V → Spin N) :
      coord v k (splice S η ξ) = coord v k η := by simp [coord, splice, hk]
  have hDe (ξ) : M ξ * D ξ = Markov.moment J h S (fun σ => coord u i σ * coord w j σ) ξ -
      Markov.moment J h S (fun σ => given J h S (coord u i) σ * given J h S (coord w j) σ) ξ := by
    have h3 (K : (V → Spin N) → ℝ) : Markov.moment J h S K ξ = M ξ * given J h S K ξ :=
      (mul_div_cancel₀ _ (hM ξ).ne').symm
    rw [h3, h3 fun σ => given J h S (coord u i) σ * given J h S (coord w j) σ,
      given_mul (given_dependsOn S _), given_of_dependsOn (given_dependsOn S _), ← mul_sub]
    congr 1
    rw [given_eq_mean hJ, given_eq_mean hJ, given_eq_mean hJ]
    simp only [hr hi, hr hj]
    rfl
  have cuw : Continuous fun σ : V → Spin N => coord u i σ * coord w j σ := cu.fun_mul cw
  have cg : Continuous fun σ => given J h S (coord u i) σ * given J h S (coord w j) σ :=
    (continuous_given S cu).fun_mul (continuous_given S cw)
  have h1 : vacuum J h 1 * (mean (spins J h) (fun σ => coord u i σ * coord w j σ) -
      overlap J h S (coord u i) (coord w j)) = ∫ ξ, M ξ * D ξ ∂prior V N := by
    simp only [hDe]
    rw [integral_sub (Mark.integrable_prior (Markov.continuous_moment J h S cuw))
      (Mark.integrable_prior (Markov.continuous_moment J h S cg)),
      Markov.integral_moment J h S cuw, Markov.integral_moment J h S cg, integral_spins,
      integral_spins, overlap]
    ring
  have hK : Continuous fun ξ : V → Spin N =>
      openKernel (off J (S : Set V)) (rest J h S (vectors ξ)) i j :=
    (Markov.continuous_openKernel (Markov.off_nonneg hJ0 _) i j).comp
      ((Markov.continuous_rest J h S).comp Markov.continuous_vectors)
  have cM : Continuous M := Markov.continuous_moment J h S continuous_const
  have h2 : |∫ ξ, M ξ * D ξ ∂prior V N| ≤ ‖u‖ * ‖w‖ * (vacuum J h 1 * avoidKernel J h S i j) := by
    rw [← integral_openKernel hJ hi j, ← integral_const_mul]
    have c1 : Continuous fun ξ => ‖u‖ * ‖w‖ * (M ξ *
        openKernel (off J (S : Set V)) (rest J h S (vectors ξ)) i j) :=
      continuous_const.fun_mul (cM.fun_mul hK)
    refine norm_integral_le_of_norm_le (f := fun ξ => M ξ * D ξ) (Mark.integrable_prior c1)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hM ξ)]
    exact (mul_le_mul_of_nonneg_left (hD ξ) (hM ξ).le).trans_eq (by ring)
  rw [← h1, abs_mul, abs_of_pos hZ] at h2
  refine le_of_mul_le_mul_left ?_ hZ
  linarith

section Axis

variable (hJ : ∀ x y, J x y = J y x) (he : ‖e‖ = 1) (hh : ∀ x, ⟪e, h x⟫_ℝ = 0)
include hJ he hh

/-- The two-point function of the axis is the kernel of the open paths. -/
theorem mean_coord_mul (i j : V) :
    mean (spins J h) (fun σ => coord e i σ * coord e j σ) = openKernel J h i j := by
  have h1 := mean_pair hJ hh e i j
  rwa [real_inner_self_eq_norm_sq, he, one_pow, one_mul] at h1

variable (hJ0 : ∀ x y, 0 ≤ J x y)
include hJ0

/-- Equation (1) with the weights of the paths, continuity/predict-ward.md. -/
theorem overlap_mem (S : Finset V) (i j : V) : overlap J h S (coord e i) (coord e j) ∈
    Set.Icc (openKernel J h i j - avoidKernel J h S i j)
      (openKernel J h i j + avoidKernel J h S i j) := by
  have h1 := abs_pairing_sub_overlap_le (h := h) hJ hJ0 S e e i j
  rw [mean_coord_mul hJ he hh, he, one_mul, one_mul, abs_le] at h1
  exact ⟨by linarith, by linarith⟩

/-- Two predictions on the axis have a nonnegative pairing. -/
theorem overlap_nonneg (S : Finset V) (i j : V) : 0 ≤ overlap J h S (coord e i) (coord e j) :=
  (sub_nonneg.mpr (avoidKernel_le hJ0 i j)).trans (overlap_mem hJ he hh hJ0 S i j).1

theorem overlap_le_two (S : Finset V) (i j : V) :
    overlap J h S (coord e i) (coord e j) ≤ 2 * openKernel J h i j := by
  have := (overlap_mem hJ he hh hJ0 S i j).2
  linarith [avoidKernel_le (h := h) (S := S) hJ0 i j]

/-- Equality holds in (1) if the observed set separates the two sites. -/
theorem overlap_of_separated {W : Set V} {i j : V} (hi : i ∈ W) (hj : j ∉ W ∨ j ∈ S)
    (hW : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → x ∈ S ∨ y ∈ S) :
    overlap J h S (coord e i) (coord e j) = openKernel J h i j := by
  have h1 := overlap_mem hJ he hh hJ0 S i j
  rw [avoidKernel_eq_zero hi hj hW, sub_zero, add_zero, Set.Icc_self] at h1
  exact h1

end Axis

/-- The probability that the marked path from `i` to `j` avoids `S`. It is zero if the kernel vanishes. -/
def avoidChance (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (i j : V) : ℝ :=
  avoidKernel J h S i j / openKernel J h i j

theorem avoidChance_mem (hJ0 : ∀ x y, 0 ≤ J x y) (S : Finset V) (i j : V) :
    avoidChance J h S i j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (avoidKernel_nonneg hJ0 i j) (openKernel_nonneg hJ0 i j),
    div_le_one_of_le₀ (avoidKernel_le hJ0 i j) (openKernel_nonneg hJ0 i j)⟩

theorem mul_avoidChance (hJ0 : ∀ x y, 0 ≤ J x y) (S : Finset V) (i j : V) :
    openKernel J h i j * avoidChance J h S i j = avoidKernel J h S i j := by
  rcases eq_or_ne (openKernel J h i j) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact le_antisymm (avoidKernel_nonneg hJ0 i j) (h0 ▸ avoidKernel_le hJ0 i j)
  · exact mul_div_cancel₀ _ h0

/-- Equation (1) with the probabilities that the path meets or avoids the observed
set, continuity/predict-ward.md. -/
theorem overlap_mem_chance (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1)
    (hh : ∀ x, ⟪e, h x⟫_ℝ = 0) (S : Finset V) (i j : V) :
    overlap J h S (coord e i) (coord e j) ∈
      Set.Icc (openKernel J h i j * (1 - avoidChance J h S i j))
        (openKernel J h i j * (1 + avoidChance J h S i j)) := by
  have h1 := overlap_mem hJ he hh hJ0 S i j
  rwa [mul_sub, mul_add, mul_one, mul_avoidChance hJ0]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
