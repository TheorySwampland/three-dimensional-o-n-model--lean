module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Layer
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Chain
import Mathlib.Tactic.Linarith

/-! An observable `T` that is the weighted divergence of a nonnegative field `v`
vanishing on the faces, and whose partial derivatives dominate `v`. On fine
grids the Dirichlet form of `T` with an increasing function dominates their
pairing, up to a small multiple of the supremum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter
open scoped Classical

variable {V : Type} [Fintype V]

/-- The data on the cube `[0,1]^V` with weight `exp W`. The field `v` has
`exp W v_i` with partial derivative `D i`, and `S i` is the partial derivative
of `T`. -/
structure Drift (W T : (V → ℝ) → ℝ) (v D S : V → (V → ℝ) → ℝ) (c : V → ℝ) : Prop where
  contW : Continuous W
  contT : Continuous T
  contv : ∀ i, Continuous (v i)
  contD : ∀ i, Continuous (D i)
  contS : ∀ i, Continuous (S i)
  supermodular : ∀ s ∈ Set.Icc (0 : V → ℝ) 1, ∀ t ∈ Set.Icc (0 : V → ℝ) 1,
    W s + W t ≤ W (s ⊓ t) + W (s ⊔ t)
  flux : ∀ i, HasPartial (fun t => Real.exp (W t) * v i t) (D i) i
  slope : ∀ i, HasPartial T (S i) i
  divergence : ∀ t ∈ Set.Icc (0 : V → ℝ) 1, ∑ i, D i t = -(Real.exp (W t) * T t)
  pos : ∀ i, 0 < c i
  nonneg : ∀ i, ∀ t ∈ Set.Icc (0 : V → ℝ) 1, 0 ≤ v i t
  face : ∀ i, ∀ t ∈ Set.Icc (0 : V → ℝ) 1, t i = 0 ∨ t i = 1 → v i t = 0
  inner : ∀ i, ∀ t ∈ Set.Icc (0 : V → ℝ) 1, 0 < t i → t i < 1 → 0 < v i t
  bound : ∀ i, ∀ t ∈ Set.Icc (0 : V → ℝ) 1, v i t ≤ c i * S i t

omit [Fintype V] in
theorem point_cube (n : ℕ) (u : V → Fin (n + 2)) : point n u ∈ Set.Icc (0 : V → ℝ) 1 :=
  ⟨fun i => (point_mem n u i).1, fun i => (point_mem n u i).2⟩

omit [Fintype V] in
theorem exists_grid_bound {Φ : (V → ℝ) → ℝ} (h : Continuous Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : V → ℝ) 1, |Φ t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩), hM⟩

/-- One grid step changes a continuous function by a uniformly small amount. -/
theorem uniform_step {Φ : (V → ℝ) → ℝ} (h : Continuous Φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : V → Fin (n + 2)) (i : V),
      |Φ (point n (up i u)) - Φ (point n u)| ≤ ε := by
  have hK : IsCompact (Set.Icc (0 : V → ℝ) 1) := isCompact_Icc
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous h.continuousOn) ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn u i
  rw [← Real.dist_eq]
  refine (hd _ (point_cube n _) _ (point_cube n _) ?_).le
  by_cases hu : IsMax (u i)
  · rw [up_of_isMax hu, dist_self]
    exact hδ
  rw [point_up n hu]
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun j => ?_) hn
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  · rw [Function.update_of_ne hj, dist_self]
    positivity

variable {W T : (V → ℝ) → ℝ} {v D S : V → (V → ℝ) → ℝ} {c : V → ℝ}

/-- On fine grids the energy density along an edge dominates the flux. -/
theorem Drift.edge (h : Drift W T v D S c) (i : V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : V → Fin (n + 2), ¬IsMax (u i) →
      Real.exp (W (point n u)) * v i (point n u) - ε ≤
        flow (fun u => W (point n u)) u (up i u) *
          (c i * ((T (point n (up i u)) - T (point n u)) * (n + 1))) := by
  obtain ⟨M, hM, hM'⟩ := exists_grid_bound (h.contv i)
  have hc := h.pos i
  have hhalf : Continuous fun t => Real.exp (W t / 2) := Real.continuous_exp.comp
    (h.contW.div_const 2)
  obtain ⟨H, hH, hH'⟩ := exists_grid_bound hhalf
  let η := ε / ((M + 1) + (H * H + 1) * c i)
  have hη : 0 < η := by positivity
  have hηe : η * ((M + 1) + (H * H + 1) * c i) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [(h.slope i).uniform (h.contS i) hη,
    uniform_step hhalf (show 0 < η / (H + 1) by positivity)] with n h1 h2 u hu
  have hp := point_cube n u
  have hv := h.nonneg i _ hp
  have hb := h.bound i _ hp
  have hs := (abs_le.mp (h1 u hu)).1
  have hw := (abs_le.mp (h2 u i)).1
  have hvM := (abs_le.mp (hM' _ hp)).2
  have hfe : flow (fun u => W (point n u)) u (up i u) =
      Real.exp (W (point n u) / 2) * Real.exp (W (point n (up i u)) / 2) := by
    rw [flow, ← Real.exp_add]
    congr 1
    ring
  have hee : Real.exp (W (point n u)) =
      Real.exp (W (point n u) / 2) * Real.exp (W (point n u) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hHu := (abs_le.mp (hH' _ hp)).2
  have hHn := (abs_le.mp (hH' _ (point_cube n (up i u)))).2
  have hq := Real.exp_pos (W (point n u) / 2)
  have hf1 : Real.exp (W (point n u)) - η ≤ flow (fun u => W (point n u)) u (up i u) := by
    rw [hfe, hee]
    have h3 : Real.exp (W (point n u) / 2) * (η / (H + 1)) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hw hq.le]
  have hf0 : 0 ≤ flow (fun u => W (point n u)) u (up i u) := (Real.exp_pos _).le
  have hf2 : flow (fun u => W (point n u)) u (up i u) ≤ H * H := by
    rw [hfe]
    exact mul_le_mul hHu hHn (Real.exp_pos _).le hH
  have h4 : v i (point n u) - c i * η ≤
      c i * ((T (point n (up i u)) - T (point n u)) * (n + 1)) := by
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hf0
  have h6 := mul_le_mul_of_nonneg_right hf1 hv
  have h7 := mul_le_mul_of_nonneg_right hf2 (mul_pos hc hη).le
  have h8 := mul_le_mul_of_nonneg_left hvM hη.le
  nlinarith

/-- Summation by parts of the flux against an arbitrary bounded function. -/
theorem Drift.parts (h : Drift W T v D S c) (i : V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : (V → Fin (n + 2)) → ℝ) (B : ℝ), (∀ u, |U u| ≤ B) →
      -∑ u, U u * D i (point n u) - ε * B * size V n ≤
        (n + 1) * ∑ u, (U (up i u) - U u) *
          (Real.exp (W (point n u)) * v i (point n u)) := by
  obtain ⟨M, hM, hM'⟩ := exists_grid_bound (h.contD i)
  have hlim : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < ε / (2 * (M + 1)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
  filter_upwards [(h.flux i).uniform (h.contD i) (show 0 < ε / 4 by positivity),
    uniform_step (h.contD i) (show 0 < ε / 4 by positivity), hlim] with n h1 h2 h3 U B hB
  let Φ (u : V → Fin (n + 2)) := Real.exp (W (point n u)) * v i (point n u)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => 0)
  have hz (u : V → Fin (n + 2)) (hu : IsMin (u i) ∨ IsMax (u i)) : Φ u = 0 := by
    have : v i (point n u) = 0 := by
      refine h.face i _ (point_cube n u) (hu.imp (fun hu => ?_) fun hu => ?_)
      · rw [point_apply, (isMin_iff i u).mp hu]
        simp
      · rw [point_apply, (isMax_iff i u).mp hu]
        have : (n + 1 : ℝ) ≠ 0 := by positivity
        simpa using div_self this
    simp only [Φ, this, mul_zero]
  have hd (u : V → Fin (n + 2)) (hu : ¬IsMin (u i)) :
      |(n + 1) * (Φ u - Φ (down i u)) - D i (point n u)| ≤ ε / 2 := by
    have e : up i (down i u) = u := by
      simp [down, up, Order.succ_pred_of_not_isMin hu]
    have hm : ¬IsMax (down i u i) := fun hm => hu <| by
      have h4 := up_of_isMax hm
      rw [e] at h4
      have h5 := congrFun h4 i
      rw [down, Function.update_self] at h5
      exact not_not.mp fun hn => (Order.pred_lt_of_not_isMin hn).ne h5.symm
    have h4 := h1 (down i u) hm
    have h5 := h2 (down i u) i
    rw [e] at h4 h5
    rw [abs_sub_comm] at h5
    refine (abs_sub_le _ (D i (point n (down i u))) _).trans ?_
    rw [mul_comm]
    linarith
  rw [sum_by_parts i hz]
  have h6 : |∑ u, U u * ((n + 1) * (Φ u - Φ (down i u)) - D i (point n u))| ≤
      ε * B * size V n := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      fun u : V → Fin (n + 2) => IsMin (u i)]
    refine (abs_add_le _ _).trans ?_
    have h7 : |∑ u with IsMin (u i), U u * ((n + 1) * (Φ u - Φ (down i u)) - D i (point n u))| ≤
        B * M * (size V n / (n + 2)) := by
      rw [Finset.sum_congr rfl fun u hu => by
        rw [down_of_isMin (Finset.mem_filter.mp hu).2, sub_self, mul_zero, zero_sub]]
      refine abs_sum_layer_le i 0 (isMin_iff i) fun u => ?_
      rw [abs_mul, abs_neg]
      exact mul_le_mul (hB u) (hM' _ (point_cube n u)) (abs_nonneg _) hB0
    have h8 : |∑ u with ¬IsMin (u i), U u * ((n + 1) * (Φ u - Φ (down i u)) - D i (point n u))| ≤
        B * (ε / 2) * size V n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => B * (ε / 2))
        fun u hu => ?_).trans ?_)
      · rw [abs_mul]
        exact mul_le_mul (hB u) (hd u (Finset.mem_filter.mp hu).2) (abs_nonneg _) hB0
      · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_grid, mul_comm]
    have h9 : M * (size V n / (n + 2)) ≤ ε / 2 * size V n := by
      have hs := size_pos V n
      have h10 : M / (n + 2 : ℝ) ≤ ε / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h3
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc M * (size V n / (n + 2)) = M / (n + 2) * size V n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h10 hs.le
    nlinarith [mul_le_mul_of_nonneg_left h9 hB0]
  have h11 : ∑ u, U u * ((n + 1) * (Φ u - Φ (down i u)) - D i (point n u)) =
      (n + 1) * ∑ u, U u * (Φ u - Φ (down i u)) - ∑ u, U u * D i (point n u) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h11] at h6
  have h12 := (abs_le.mp h6).2
  change _ ≤ (n + 1) * -∑ u, U u * (Φ u - Φ (down i u))
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
