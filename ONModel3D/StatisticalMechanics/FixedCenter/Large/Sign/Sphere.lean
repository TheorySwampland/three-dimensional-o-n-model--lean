module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Pair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The bound by gradients on the unit spheres, uniform-phase-diagram/center/sign.md,
(2). Given the other signs, the mean sign at one site is at most its hidden
radius times the total coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  {A : I → I → ℝ}

theorem sinh_le (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have h1 (y : ℝ) : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y :=
    (((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).congr_deriv
      (by ring)
  have h2 := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (fun y _ => (h1 y).continuousAt.continuousWithinAt)
    (fun y _ => (h1 y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [interior_Ici] at hy
      rw [(h1 y).deriv]
      exact mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.mpr (le_of_lt hy))
  have h3 := h2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h3
  linarith only [h3]

/-- The difference of two exponentials against their sum. -/
theorem abs_exp_sub_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ |(x - y) / 2| * (Real.exp x + Real.exp y) := by
  let m := (x + y) / 2
  let u := (x - y) / 2
  have hx : Real.exp x = Real.exp m * Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hy : Real.exp y = Real.exp m * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : |Real.sinh u| ≤ |u| * Real.cosh u := by
    rw [Real.abs_sinh, ← Real.cosh_abs u]
    exact sinh_le _ (abs_nonneg u)
  have h2 : Real.exp x - Real.exp y = 2 * Real.exp m * Real.sinh u := by
    rw [hx, hy, Real.sinh_eq]
    ring
  have h3 : Real.exp x + Real.exp y = 2 * Real.exp m * Real.cosh u := by
    rw [hx, hy, Real.cosh_eq]
    ring
  rw [h2, h3, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.exp m)]
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * Real.exp m)
  change _ ≤ |u| * _
  linarith only [h4]

/-- The change of the hidden exponent under one sign. -/
theorem energy_toggle (hs : ∀ i j, A i j = A j i) (h0 : ∀ i, A i i = 0) (i : I)
    (σ : I → Spin N) : energy A (hidden a σ) - energy A (hidden a (toggle a i σ)) =
      2 * ((σ i).val a * ∑ m, A i m * (σ m).val a) := by
  let y := hidden a σ
  have h1 : hidden a (toggle a i σ) = fun l => y l - 2 * (if l = i then y i else 0) := by
    funext l
    rw [hidden, toggle_hidden]
    by_cases h : l = i
    · subst h
      simp only [ite_true, y, hidden]
      ring
    · simp [h, y, hidden]
  have h2 : ∑ l, ∑ m, A l m * ((y l - 2 * (if l = i then y i else 0)) *
      (y m - 2 * (if m = i then y i else 0))) =
        ∑ l, ∑ m, A l m * (y l * y m) - 2 * (y i * ∑ m, A i m * y m) -
          2 * (y i * ∑ l, A i l * y l) := by
    have h3 (l m : I) : A l m * ((y l - 2 * (if l = i then y i else 0)) *
        (y m - 2 * (if m = i then y i else 0))) = A l m * (y l * y m) -
          (if l = i then 2 * (y i * (A i m * y m)) else 0) -
            (if m = i then 2 * (y i * (A i l * y l)) else 0) := by
      by_cases hl : l = i
      · subst hl
        by_cases hm : m = l
        · subst hm
          simp [h0]
        · simp [hm]
          ring
      · by_cases hm : m = i
        · subst hm
          simp [hl, hs l m]
          ring
        · simp [hl, hm]
    simp only [h3, Finset.sum_sub_distrib]
    simp [Finset.mul_sum]
  rw [h1, energy, energy, h2]
  change _ = 2 * (y i * ∑ m, A i m * y m)
  ring

/-- The visible part of the action is the same after a change of one hidden sign. -/
theorem action_eq (M : Model I E a) (i : I) (σ : I → Spin N) : ∃ V : ℝ,
    M.action σ = energy M.table (hidden a σ) + V ∧
      M.action (toggle a i σ) = energy M.table (hidden a (toggle a i σ)) + V := by
  refine ⟨∑ e, inner ℝ (views a σ (M.source e)) (M.matrix e (views a σ (M.target e))) +
    ∑ i, M.potential i (views a σ i), ?_, ?_⟩
  · rw [M.energy_table, Model.action, Finset.sum_add_distrib]
    simp only [views, hidden]
    ring
  · have h (j : I) : view a (toggle a i σ j) = views a σ j := congrFun (views_flip _ σ) j
    rw [M.energy_table, Model.action, Finset.sum_add_distrib]
    simp only [h, hidden]
    ring

theorem action_toggle (M : Model I E a) (i : I) (σ : I → Spin N) :
    M.action σ - M.action (toggle a i σ) =
      2 * ((σ i).val a * ∑ m, M.table i m * (σ m).val a) := by
  obtain ⟨V, h1, h2⟩ := action_eq M i σ
  rw [h1, h2, add_sub_add_right_eq_sub, energy_toggle M.table_symm M.table_self]

/-- Two different hidden coordinates are controlled by one of them. -/
theorem mean_hidden_le (M : Model I E a) {g : (I → Spin N) → ℝ} (hg : Continuous g)
    (hb : Blind a g) (h0 : ∀ σ, 0 ≤ g σ) {i j : I} (hij : j ≠ i) :
    mean M.action (fun σ => (σ i).val a * (σ j).val a * g σ) ≤
      M.degree i * mean M.action (fun σ => (σ i).val a ^ 2 * g σ) := by
  have hA := continuous_action M
  have cx (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_apply i).comp continuous_hidden
  have ct : Continuous (toggle (N := N) a i) := continuous_flip _
  let G (σ : I → Spin N) : ℝ := (σ i).val a * (σ j).val a * g σ * Real.exp (M.action σ)
  let K (σ : I → Spin N) : ℝ := (σ i).val a ^ 2 * g σ * Real.exp (M.action σ)
  have cG : Continuous G := (((cx i).mul (cx j)).mul hg).mul hA.rexp
  have cK : Continuous K := (((cx i).pow 2).mul hg).mul hA.rexp
  have h1 : ∫ σ, G (toggle a i σ) ∂prior I N = ∫ σ, G σ ∂prior I N := integral_flip _ G
  have h2 : ∫ σ, K (toggle a i σ) ∂prior I N = ∫ σ, K σ ∂prior I N := integral_flip _ K
  have iG := integrable_of_continuous cG
  have iK := integrable_of_continuous cK
  have iG' : Integrable (fun σ => G (toggle a i σ)) (prior I N) :=
    integrable_of_continuous (cG.comp ct)
  have iK' : Integrable (fun σ => K (toggle a i σ)) (prior I N) :=
    integrable_of_continuous (cK.comp ct)
  have hd : 0 ≤ M.degree i := by
    rw [← M.sum_table_row]
    exact Finset.sum_nonneg fun j _ => M.table_nonneg i j
  have hp (σ : I → Spin N) : G σ + G (toggle a i σ) ≤ M.degree i * (K σ + K (toggle a i σ)) := by
    have e1 : (toggle a i σ i).val a = -(σ i).val a := by rw [toggle_hidden, ite_eq_left rfl]
    have e2 : (toggle a i σ j).val a = (σ j).val a := by rw [toggle_hidden, ite_eq_right hij]
    have e3 : g (toggle a i σ) = g σ := hb _ σ
    have e4 : G σ + G (toggle a i σ) = (σ i).val a * (σ j).val a * g σ *
        (Real.exp (M.action σ) - Real.exp (M.action (toggle a i σ))) := by
      simp only [G, e1, e2, e3]
      ring
    have e5 : K σ + K (toggle a i σ) = (σ i).val a ^ 2 * g σ *
        (Real.exp (M.action σ) + Real.exp (M.action (toggle a i σ))) := by
      simp only [K, e1, e3]
      ring
    have e6 := abs_exp_sub_le (M.action σ) (M.action (toggle a i σ))
    rw [action_toggle, mul_div_cancel_left₀ _ two_ne_zero, abs_mul] at e6
    have e7 : |∑ m, M.table i m * (σ m).val a| ≤ M.degree i := by
      rw [← M.sum_table_row]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [abs_mul, abs_of_nonneg (M.table_nonneg i m)]
      exact mul_le_of_le_one_right (M.table_nonneg i m) (abs_hidden_le σ m)
    let s := Real.exp (M.action σ) + Real.exp (M.action (toggle a i σ))
    have hs : 0 ≤ s := by positivity
    have e8 : |Real.exp (M.action σ) - Real.exp (M.action (toggle a i σ))| ≤
        |(σ i).val a| * M.degree i * s :=
      e6.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e7 (abs_nonneg _)) hs)
    rw [e4, e5]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (h0 σ)]
    calc |(σ i).val a| * |(σ j).val a| * g σ *
          |Real.exp (M.action σ) - Real.exp (M.action (toggle a i σ))|
        ≤ |(σ i).val a| * 1 * g σ * (|(σ i).val a| * M.degree i * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_hidden_le σ j)
            (abs_nonneg _)) (h0 σ)) e8 (abs_nonneg _)
              (mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one) (h0 σ))
      _ = M.degree i * ((σ i).val a ^ 2 * g σ * s) := by
          rw [← sq_abs ((σ i).val a)]
          ring
  have hi : 2 * ∫ σ, G σ ∂prior I N ≤ M.degree i * (2 * ∫ σ, K σ ∂prior I N) := by
    have h3 := integral_mono (iG.add iG') ((iK.add iK').const_mul (M.degree i)) hp
    have h4 : ∫ σ, (G σ + G (toggle a i σ)) ∂prior I N = 2 * ∫ σ, G σ ∂prior I N := by
      rw [integral_add iG iG', h1, two_mul]
    have h5 : ∫ σ, M.degree i * (K σ + K (toggle a i σ)) ∂prior I N =
        M.degree i * (2 * ∫ σ, K σ ∂prior I N) := by
      rw [integral_const_mul, integral_add iK iK', h2, two_mul]
    exact h4.symm.le.trans (h3.trans h5.le)
  have hZ := LeeYang.partition_pos hA
  rw [mean, mean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  linarith only [hi]

omit [Fintype I] in
/-- The hidden coordinate squared bounds the spherical part of the gradient from below. -/
theorem hidden_slope_le (F : (I → View a) → ℝ) (i : I) (σ : I → Spin N) :
    (σ i).val a ^ 2 * ‖slope F i (views a σ)‖ ^ 2 ≤ sphereSq F i (views a σ) := by
  have h1 := (slope F i (views a σ)).le_opNorm (views a σ i)
  have h2 : (slope F i (views a σ) (views a σ i)) ^ 2 ≤
      (‖slope F i (views a σ)‖ * ‖views a σ i‖) ^ 2 := by
    rw [← sq_abs (slope F i (views a σ) (views a σ i))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : ‖views a σ i‖ ^ 2 = 1 - (σ i).val a ^ 2 := norm_view_sq (σ i)
  rw [mul_pow, h3] at h2
  rw [sphereSq]
  linarith only [h2]

/-- Equation (2) of center/sign.md. -/
theorem sphereBound (hN : 2 ≤ N.val) (M : Model I E a) (hT : Tabled M) : SphereBound M := by
  intro S F hF hS D hD
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨b, hb⟩ := exists_ne a
  have hA := continuous_action M
  have cx (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_apply i).comp continuous_hidden
  refine (covariance_le_moment hb.symm M hT S hF hS (fun _ => 1) fun _ _ => one_pos).trans ?_
  let m (i : I) : ℝ := mean M.action (fun σ => (σ i).val a ^ 2 * ‖slope F i (views a σ)‖ ^ 2)
  have hm (i : I) : 0 ≤ m i := div_nonneg (integral_nonneg fun σ => by positivity)
    (LeeYang.partition_pos hA).le
  have h1 (i j : I) : mean M.action (fun σ => (σ i).val a * (σ j).val a *
      ‖slope F i (views a σ)‖ ^ 2) ≤ max 1 D * m i := by
    by_cases hij : j = i
    · subst hij
      simp only [← sq]
      exact le_mul_of_one_le_left (hm j) (le_max_left _ _)
    · exact (mean_hidden_le M (continuous_slope_norm hF i) (blind_slope F i)
        (fun σ => sq_nonneg _) hij).trans (mul_le_mul_of_nonneg_right
          ((hD i).trans (le_max_right _ _)) (hm i))
  have cs (i : I) : Continuous fun σ : I → Spin N => sphereSq F i (views a σ) := by
    have h2 : Continuous fun σ : I → Spin N => slope F i (views a σ) (views a σ i) := by
      have h3 (σ : I → Spin N) : slope F i (views a σ) (views a σ i) =
          ∑ k, (σ i).val k.val * slope F i (views a σ) (EuclideanSpace.single k 1) := by
        have h4 : views a σ i = ∑ k, (σ i).val k.val • EuclideanSpace.single k (1:ℝ) := by
          ext l
          simp [Finset.sum_apply, Pi.single_apply, views, view]
        conv_lhs => rw [h4, map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
      simp only [h3]
      exact continuous_finsetSum _ fun k _ => (((EuclideanSpace.proj (𝕜 := ℝ) k.val).continuous.comp
        continuous_subtypeVal).comp (continuous_apply i)).mul (continuous_slope hF i _)
    exact (continuous_slope_norm hF i).sub (h2.pow 2)
  have h2 (i : I) : m i ≤ mean M.action (fun σ => sphereSq F i (views a σ)) :=
    LayerBridge.Capacity.mean_mono hA (((cx i).pow 2).mul (continuous_slope_norm hF i)) (cs i)
      fun σ => hidden_slope_le F i σ
  have h0 : 0 ≤ max 1 D := zero_le_one.trans (le_max_left _ _)
  calc ∑ i ∈ S, ∑ j ∈ S, (1:ℝ) / 1 * mean M.action (fun σ => (σ i).val a * (σ j).val a *
        ‖slope F i (views a σ)‖ ^ 2) ≤ ∑ i ∈ S, ∑ _j ∈ S, max 1 D * m i :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [div_one, one_mul]
          exact h1 i j
    _ = max 1 D * S.card * ∑ i ∈ S, m i := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i)
        (mul_nonneg h0 (Nat.cast_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
