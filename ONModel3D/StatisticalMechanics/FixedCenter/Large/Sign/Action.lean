module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Table

/-! The action with one hidden ferromagnet satisfies the hypotheses of the density
theorem, and its conditional drift is the operator of
uniform-phase-diagram/center/sign.md, lines 66–78 and 97–121. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_mul ev_X ev_add ev_sub ev_sum ev_C
  ev_neg continuous_ev integrable_ev evC evC_apply rot_visible visible_pderiv weight_apply)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ}

theorem energy_toggle_le (A : I → I → ℝ) (i : I) (σ : I → Spin N) :
    |energy A (hidden a σ) - energy A (hidden a (toggle a i σ))| ≤
      2 * (∑ l, ∑ m, |A l m|) * |(σ i).val a| := by
  have h1 (l m : I) : |(σ l).val a * (σ m).val a -
      (toggle a i σ l).val a * (toggle a i σ m).val a| ≤ 2 * |(σ i).val a| := by
    have hl : |(σ l).val a| ≤ 1 := abs_hidden_le σ l
    have hm : |(σ m).val a| ≤ 1 := abs_hidden_le σ m
    have h2 (x y : ℝ) (hy : |y| ≤ 1) : |x * y - -x * y| ≤ 2 * |x| := by
      rw [show x * y - -x * y = 2 * (x * y) by ring, abs_mul, abs_two, abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hy (abs_nonneg x)]
    rw [toggle_hidden, toggle_hidden]
    split_ifs with h3 h4 h4
    · rw [neg_mul_neg, sub_self, abs_zero]
      positivity
    · subst h3
      exact h2 _ _ hm
    · subst h4
      rw [mul_comm, mul_comm ((σ l).val a) (-_)]
      exact h2 _ _ hl
    · rw [sub_self, abs_zero]
      positivity
  have h2 : energy A (hidden a σ) - energy A (hidden a (toggle a i σ)) =
      (∑ l, ∑ m, A l m * ((σ l).val a * (σ m).val a -
        (toggle a i σ l).val a * (toggle a i σ m).val a)) / 2 := by
    simp only [energy, hidden, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h2, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3 : ∑ l, |∑ m, A l m * ((σ l).val a * (σ m).val a -
      (toggle a i σ l).val a * (toggle a i σ m).val a)| ≤
        ∑ l, ∑ m, |A l m| * (2 * |(σ i).val a|) := Finset.sum_le_sum fun l _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h1 l m) (abs_nonneg _))
  refine h3.trans ?_
  simp only [← Finset.sum_mul]
  have h4 : (0 : ℝ) ≤ (∑ l, ∑ m, |A l m|) * |(σ i).val a| := by positivity
  linarith only [h4]

/-- The action is bounded and depends weakly on every single sign. -/
theorem steady_action (A : I → I → ℝ) (hV : V ∈ visible I a a) :
    ∃ s, Steady a (hiddenPoly a A + V) s := by
  let S : Poly I N := hiddenPoly a A + V
  let B := ∑ l, ∑ m, |A l m|
  have hB : 0 ≤ B := by positivity
  refine ⟨1 + ‖evC S‖ + B, by linarith only [hB, norm_nonneg (evC S)], fun σ => ?_, fun i σ => ?_⟩
  · have := (evC S).norm_coe_le_norm σ
    rw [Real.norm_eq_abs, evC_apply] at this
    linarith only [this, hB]
  · have h1 : ev V (toggle a i σ) = ev V σ := blind_ev hV _ σ
    rw [ev_add, ev_add, ev_hiddenPoly, ev_hiddenPoly, h1, add_sub_add_right_eq_sub]
    refine (energy_toggle_le A i σ).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith only [norm_nonneg (evC S)]

/-- A hidden moment against a visible polynomial. -/
theorem integral_action (hV : V ∈ visible I a a) (i : I) {p : Poly I N} (hp : p ∈ visible I a a) :
    ∫ σ, ev (X (i, a) * (loadPoly a c * p)) σ * Real.exp (ev (hiddenPoly a A + V) σ) ∂prior I N =
      reading a V (first A c i) p := by
  have h1 : first A c i = spread fun y => y i * (load c y * Real.exp (energy A y)) :=
    funext fun x => first_eq i x
  have h2 : Continuous fun y : I → ℝ => y i * (load c y * Real.exp (energy A y)) :=
    (continuous_apply i).mul ((continuous_load c).mul (continuous_energy A).rexp)
  rw [h1, reading_spread hV hp h2, reading]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [ev_add, ev_mul, ev_X, ev_hiddenPoly, ev_loadPoly, Real.exp_add]
  simp only [hidden]
  ring

omit [Fintype I] [DecidableEq I] in
theorem exists_pos_le {f : (I → Spin N) → ℝ} (hf : Continuous f) (h : ∀ σ, 0 < f σ) :
    ∃ r > 0, ∀ σ, r ≤ f σ := by
  rcases isEmpty_or_nonempty (I → Spin N) with he | he
  · exact ⟨1, one_pos, fun σ => (he.false σ).elim⟩
  · obtain ⟨τ, -, hτ⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
    exact ⟨f τ, h τ, fun σ => hτ (Set.mem_univ σ)⟩

/-- Positive weights give coercivity. -/
theorem coercive_action (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 < c i) (hV : V ∈ visible I a a) :
    Coercive a c (hiddenPoly a A + V) := by
  obtain ⟨r, hr, hr'⟩ := exists_pos_le (N := N) (I := I) (f := fun σ => mass A (hidden a σ) *
    Real.exp (ev V σ)) ((continuous_mass.comp continuous_hidden).mul (continuous_ev V).rexp)
      fun σ => mul_pos (mass_pos _) (Real.exp_pos _)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ i, δ ≤ c i := by
    rcases isEmpty_or_nonempty I with he | he
    · exact ⟨1, one_pos, fun i => (he.false i).elim⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min c
      exact ⟨c j, hc j, hj⟩
  refine ⟨δ * r, mul_pos hδ hr, fun φ hφ => ?_⟩
  rw [radialForm, form, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_action hV i (mul_mem (visible_pderiv hφ _) (visible_pderiv hφ _)), reading,
    ← integral_const_mul]
  have cx : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_ev (X (i, a))).congr fun σ => ev_X _ σ
  refine integral_mono ((integrable_of_continuous ((cx.pow 2).mul
    ((continuous_ev _).pow 2))).const_mul _) (integrable_reading V _ (continuous_first i))
      fun σ => ?_
  have h1 := first_ge hA (fun i => (hc i).le) i (hidden a σ)
  have h2 : 0 ≤ mass A (hidden a σ) := (mass_pos _).le
  have h3 : δ * ((σ i).val a ^ 2 * mass A (hidden a σ)) ≤ first A c i (hidden a σ) :=
    (mul_le_mul_of_nonneg_right (hδ' i) (mul_nonneg (sq_nonneg _) h2)).trans h1
  simp only [ev_mul]
  calc δ * r * ((σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2)
      = r * (δ * (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2) := by ring
    _ ≤ mass A (hidden a σ) * Real.exp (ev V σ) *
          (δ * (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2) :=
        mul_le_mul_of_nonneg_right (hr' σ) (by positivity)
    _ = δ * ((σ i).val a ^ 2 * mass A (hidden a σ)) *
          (ev (pderiv (i, k) φ) σ ^ 2 * Real.exp (ev V σ)) := by ring
    _ ≤ first A c i (hidden a σ) * (ev (pderiv (i, k) φ) σ ^ 2 * Real.exp (ev V σ)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
