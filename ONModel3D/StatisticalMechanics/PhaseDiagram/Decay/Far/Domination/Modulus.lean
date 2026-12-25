module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Frame
import Mathlib.Tactic

/-! The prediction of a window has a modulus of continuity in the observed spins which does
not depend on the graph. Only the sum of the couplings at one site and the total weight of
the window enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Function Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean prior partition)
open Markov (spins rest off vectors)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] {N : ℕ+} {H G F : (V → Spin N) → ℝ} {δ K : ℝ}

/-- The Gibbs mean of a nonnegative observable under a small change of the energy. -/
theorem mean_le_exp (hH : Continuous H) (hG : Continuous G) (hF : Continuous F) (h0 : ∀ σ, 0 ≤ F σ)
    (h : ∀ σ, |H σ - G σ| ≤ δ) : mean H F ≤ Real.exp (2 * δ) * mean G F := by
  have hi {F : (V → Spin N) → ℝ} (hF : Continuous F) : Integrable F (prior V N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have pH := LeeYang.partition_pos hH
  have pG := LeeYang.partition_pos hG
  have e1 (σ) : Real.exp (H σ) ≤ Real.exp δ * Real.exp (G σ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h σ)).2])
  have e2 (σ) : Real.exp (G σ) ≤ Real.exp δ * Real.exp (H σ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h σ)).1])
  have h1 : ∫ σ, F σ * Real.exp (H σ) ∂prior V N ≤
      Real.exp δ * ∫ σ, F σ * Real.exp (G σ) ∂prior V N := by
    rw [← integral_const_mul]
    refine integral_mono (hi (hF.mul hH.rexp)) (hi (continuous_const.mul (hF.mul hG.rexp))) fun σ => ?_
    exact (mul_le_mul_of_nonneg_left (e1 σ) (h0 σ)).trans_eq (by ring)
  have h2 : partition G ≤ Real.exp δ * partition H := by
    rw [partition, partition, ← integral_const_mul]
    exact integral_mono (hi hG.rexp) (hi (continuous_const.mul hH.rexp)) e2
  have h3 : 0 ≤ ∫ σ, F σ * Real.exp (G σ) ∂prior V N :=
    integral_nonneg fun σ => mul_nonneg (h0 σ) (Real.exp_pos _).le
  rw [mean, mean, mul_div_assoc', div_le_div_iff₀ pH pG]
  calc _ ≤ (Real.exp δ * ∫ σ, F σ * Real.exp (G σ) ∂prior V N) * (Real.exp δ * partition H) :=
        mul_le_mul h1 h2 pG.le (mul_nonneg (Real.exp_pos _).le h3)
    _ = _ := by rw [two_mul, Real.exp_add]; ring

/-- The Gibbs mean of a bounded observable under a small change of the energy. -/
theorem abs_mean_sub_le (hH : Continuous H) (hG : Continuous G) (hF : Continuous F)
    (hK : ∀ σ, |F σ| ≤ K) (h : ∀ σ, |H σ - G σ| ≤ δ) :
    |mean H F - mean G F| ≤ 2 * K * (Real.exp (2 * δ) - 1) := by
  have key {H G : (V → Spin N) → ℝ} (hH : Continuous H) (hG : Continuous G)
      (h : ∀ σ, |H σ - G σ| ≤ δ) : mean H F - mean G F ≤ 2 * K * (Real.exp (2 * δ) - 1) := by
    have h1 := mean_le_exp hH hG (hF.fun_add continuous_const)
      (fun σ => by linarith [(abs_le.mp (hK σ)).1] : ∀ σ, 0 ≤ F σ + K) h
    rw [mean_add _ hF continuous_const hH, mean_add _ hF continuous_const hG, mean_const hH,
      mean_const hG] at h1
    have h2 := mean_le hG hF fun σ => (abs_le.mp (hK σ)).2
    have h3 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by
      obtain ⟨σ⟩ : Nonempty (V → Spin N) := by
        by_contra hn
        have := LeeYang.partition_pos (N := N) hH
        rw [not_nonempty_iff] at hn
        rw [partition, integral_of_isEmpty] at this
        exact lt_irrefl _ this
      linarith [(abs_nonneg _).trans (h σ)])
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h3)]
  rw [abs_le]
  have h1 := key hG hH fun σ => by rw [abs_sub_comm]; exact h σ
  exact ⟨by linarith, key hH hG h⟩

variable [DecidableEq V] {J : V → V → ℝ} {S : Finset V} {a : V → ℝ}

omit [DecidableEq V] in
theorem abs_load_le (a : V → ℝ) {e : SpinSpace N} (he : ‖e‖ = 1) (σ : V → Spin N) :
    |load a e σ| ≤ ∑ x, |a x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_coord_le e x σ).trans_eq he)

theorem abs_guess_le (hJ : ∀ x y, J x y = J y x) (a : V → ℝ) {e : SpinSpace N} (he : ‖e‖ = 1)
    (ξ : V → Spin N) : |guess J S a e ξ| ≤ ∑ x, |a x| := by
  rw [guess, given_eq_mean hJ]
  exact abs_mean_le (Markov.continuous_spins _ _) ((continuous_load a e).comp
    ((Markov.continuous_splice S).comp (continuous_id.prodMk continuous_const)))
      fun η => abs_load_le a he _

/-- The modulus of continuity of the predictions. -/
theorem abs_guess_sub_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {B : ℝ}
    (hB : ∀ z, ∑ x, J x z ≤ B) (haS : ∀ x ∈ S, a x = 0) {e : SpinSpace N} (he : ‖e‖ = 1)
    (ξ ξ' : V → Spin N) : |guess J S a e ξ - guess J S a e ξ'| ≤
      2 * (∑ x, |a x|) * (Real.exp (2 * (B * ∑ z ∈ S, ‖(ξ z).val - (ξ' z).val‖)) - 1) := by
  have hl (ξ η : V → Spin N) : load a e (splice S η ξ) = load a e η := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [haS x hx]
    · simp [coord, splice, hx]
  rw [guess, given_eq_mean hJ, given_eq_mean hJ]
  simp only [hl]
  refine abs_mean_sub_le (Markov.continuous_spins _ _) (Markov.continuous_spins _ _)
    (continuous_load a e) (abs_load_le a he) fun η => ?_
  have h1 : spins (off J (S : Set V)) (rest J 0 S (vectors ξ)) η -
      spins (off J (S : Set V)) (rest J 0 S (vectors ξ')) η =
        ∑ x, ⟪rest J 0 S (vectors ξ) x - rest J 0 S (vectors ξ') x, (η x).val⟫_ℝ := by
    simp only [spins, action, inner_sub_left, Finset.sum_sub_distrib, vectors]
    ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 (x : V) : |⟪rest J 0 S (vectors ξ) x - rest J 0 S (vectors ξ') x, (η x).val⟫_ℝ| ≤
      ∑ z ∈ S, J x z * ‖(ξ z).val - (ξ' z).val‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_eq_of_mem_sphere, mul_one]
    by_cases hx : x ∈ S
    · simp only [rest, hx, ite_true, sub_self, norm_zero]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hJ0 x z) (norm_nonneg _)
    · have e1 : rest J 0 S (vectors ξ) x - rest J 0 S (vectors ξ') x =
          ∑ z ∈ S, J x z • ((ξ z).val - (ξ' z).val) := by
        simp only [rest, hx, ite_false, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, smul_sub,
          vectors]
      rw [e1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hJ0 x z)]
  refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
