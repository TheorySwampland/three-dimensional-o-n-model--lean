module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Circle
import Mathlib.Tactic

/-! A circle graph with a layer of edges removed. The angles beyond the layer
are independent of the angles before it, and the density of both groups is
controlled by a quarter turn between them,
uniform-phase-diagram/center/predict.md, lines 31–55. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram
open LayerBridge.Twist (graphWeight continuous_graphWeight graphWeight_pos fixAngles
  fixAngles_preserving Separates)

/-- A profile which vanishes at zero and beyond `2c` and equals one at `c` and `c+1`. -/
def tent (c n : ℕ) : ℝ :=
  if n ≤ c then n / c else if n ≤ 2 * c + 1 then (2 * c + 1 - n) / c else 0

theorem tent_zero (c : ℕ) : tent c 0 = 0 := by simp [tent]

theorem tent_far {c n : ℕ} (hn : 2 * c + 1 ≤ n) : tent c n = 0 := by
  rw [tent]
  split_ifs with h1 h2
  · omega
  · have : n = 2 * c + 1 := le_antisymm h2 hn
    rw [this]
    simp
  · rfl

theorem tent_top {c n : ℕ} (hc : 0 < c) (hn : n = c ∨ n = c + 1) : tent c n = 1 := by
  have h : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  rcases hn with rfl | rfl
  · simp [tent, h]
  · rw [tent, ite_eq_right (by omega), ite_eq_left (by omega)]
    push_cast
    field_simp
    ring

theorem tent_step {c n k : ℕ} (hc : 0 < c) (h1 : n ≤ k + 1) (h2 : k ≤ n + 1) :
    |tent c n - tent c k| ≤ 1 / c := by
  wlog h : n ≤ k generalizing n k
  · rw [abs_sub_comm]
    exact this h2 h1 (by omega)
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hk : k = n ∨ k = n + 1 := by omega
  rcases hk with rfl | rfl
  · rw [sub_self, abs_zero]
    positivity
  rcases lt_trichotomy n c with h3 | rfl | h3
  · rw [tent, tent, ite_eq_left h3.le, ite_eq_left (by omega), ← sub_div, abs_div,
      abs_of_pos hc']
    refine div_le_div_of_nonneg_right ?_ hc'.le
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · rw [tent_top hc (Or.inl rfl), tent_top hc (Or.inr rfl), sub_self, abs_zero]
    positivity
  · rcases le_or_gt (2 * c + 1) n with h4 | h4
    · rw [tent_far h4, tent_far (by omega), sub_self, abs_zero]
      positivity
    · rw [tent, tent, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ← sub_div, abs_div, abs_of_pos hc']
      refine div_le_div_of_nonneg_right ?_ hc'.le
      push_cast
      rw [abs_le]
      constructor <;> linarith

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {u v : E → I} {A : E → ℝ}

/-- Split the integration variables into the pinned and the free coordinates. -/
theorem integral_fixAngles (S : Finset I) {F : (I → Circle) → ℝ} (hF : Continuous F) :
    (∫ z, F z ∂XY.product I) = ∫ w, ∫ y, F (fixAngles S w y) ∂XY.product I ∂XY.product I := by
  have hp := fixAngles_preserving (I := I) S
  refine ((integral_map hp.aemeasurable hF.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ z, F z ∂μ) hp.map_eq)).symm.trans ?_
  exact integral_prod _ ((hF.comp (LayerBridge.Twist.continuous_fixAngles S)
    ).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The free side of a separated graph obeys the Gaussian bound with a table
which depends on the other side. -/
theorem integral_screen_le (P : Finset I) (hA : ∀ e, 0 ≤ A e)
    (hs : ∀ e, A e ≠ 0 → (u e ∈ P ∧ v e ∈ P) ∨ (u e ∉ P ∧ v e ∉ P)) (S : Finset E)
    (hS : ∀ e ∈ S, u e ∈ P ∧ v e ∈ P) {x : E → (I → Circle) → ℝ} (hx : ∀ e, Continuous (x e))
    (hd : ∀ e z w, (∀ k ∉ P, z k = w k) → x e z = x e w) {β : ℝ} (hβ : ∀ e, A e ≤ β) :
    (∫ z, Real.exp ((∑ e ∈ S, A e * x e z * XY.im (z (u e) / z (v e))) -
        ∑ e ∈ S, β * x e z ^ 2 / 2) * graphWeight u v A z ∂XY.product I) ≤
      ∫ z, graphWeight u v A z ∂XY.product I := by
  classical
  let F (z : I → Circle) := Real.exp ((∑ e ∈ S, A e * x e z * XY.im (z (u e) / z (v e))) -
    ∑ e ∈ S, β * x e z ^ 2 / 2)
  let A₁ (e : E) := if u e ∈ P ∧ v e ∈ P then A e else 0
  let A₂ (e : E) := if u e ∈ P ∧ v e ∈ P then 0 else A e
  let fix (w y : I → Circle) := fixAngles Pᶜ w y
  have hin {k : I} (hk : k ∈ P) (w y : I → Circle) : fix w y k = y k := by
    simp [fix, fixAngles, hk]
  have hout {k : I} (hk : k ∉ P) (w y : I → Circle) : fix w y k = w k := by
    simp [fix, fixAngles, hk]
  have hw (w y : I → Circle) : graphWeight u v A (fix w y) =
      graphWeight u v A₂ w * graphWeight u v A₁ y := by
    simp only [graphWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    by_cases hP : u e ∈ P ∧ v e ∈ P
    · simp only [A₁, A₂, ite_eq_left hP, hin hP.1, hin hP.2, zero_mul, zero_add]
    · simp only [A₁, A₂, ite_eq_right hP, zero_mul, add_zero]
      by_cases h0 : A e = 0
      · simp only [h0, zero_mul]
      · obtain hh | hh := hs e h0
        · exact absurd hh hP
        · rw [hout hh.1, hout hh.2]
  have hcF : Continuous F := by
    refine (Continuous.sub (continuous_finsetSum _ fun e _ => ?_)
      (continuous_finsetSum _ fun e _ => ?_)).rexp
    · exact (continuous_const.mul (hx e)).mul
        (XY.continuous_im.comp ((continuous_apply (u e)).div' (continuous_apply (v e))))
    · exact (continuous_const.mul ((hx e).pow 2)).div_const _
  have hcA := continuous_graphWeight u v A
  have hi (w : I → Circle) : (∫ y, F (fix w y) * graphWeight u v A (fix w y) ∂XY.product I) ≤
      ∫ y, graphWeight u v A (fix w y) ∂XY.product I := by
    have hfx (e : E) (y : I → Circle) : x e (fix w y) = x e w := hd e _ _ fun k hk => hout hk w y
    let r (e : E) := if e ∈ S then x e w else 0
    have he (y : I → Circle) : F (fix w y) * graphWeight u v A (fix w y) =
        (graphWeight u v A₂ w * Real.exp (-∑ e ∈ S, β * x e w ^ 2 / 2)) *
          (graphWeight u v A₁ y * Real.exp (∑ e, A₁ e * r e * XY.im (y (u e) / y (v e)))) := by
      have h1 : (∑ e ∈ S, A e * x e (fix w y) * XY.im (fix w y (u e) / fix w y (v e))) =
          ∑ e, A₁ e * r e * XY.im (y (u e) / y (v e)) := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun e _ he => by
          simp only [r, ite_eq_right he, mul_zero, zero_mul]]
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨h2, h3⟩ := hS e he
        simp only [A₁, r, ite_eq_left he, ite_eq_left (And.intro h2 h3), hfx, hin h2, hin h3]
      change Real.exp (_ - _) * _ = _
      rw [h1, hw, sub_eq_add_neg, Real.exp_add]
      simp only [hfx]
      ring
    have e1 : (∫ y, graphWeight u v A (fix w y) ∂XY.product I) =
        graphWeight u v A₂ w * ∫ y, graphWeight u v A₁ y ∂XY.product I := by
      simp only [hw, integral_const_mul]
    rw [integral_congr_ae (ae_of_all _ he), integral_const_mul, e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (graphWeight_pos _ _ _ _).le
    have hA₁ (e : E) : 0 ≤ A₁ e := by
      simp only [A₁]
      split_ifs
      exacts [hA e, le_rfl]
    have ht := integral_tilt_le u v hA₁ r
    have hZ : 0 ≤ ∫ z, graphWeight u v A₁ z ∂XY.product I :=
      integral_nonneg fun z => (graphWeight_pos _ _ _ _).le
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_of_le_one_left hZ (Real.exp_le_one_iff.mpr ?_)
    have hq : (∑ e, A₁ e * r e ^ 2 / 2) ≤ ∑ e ∈ S, β * x e w ^ 2 / 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun e _ he => by
        simp only [r, ite_eq_right he]
        ring]
      refine Finset.sum_le_sum fun e he => ?_
      simp only [r, ite_eq_left he, A₁, ite_eq_left (hS e he)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hβ e) (sq_nonneg _)) zero_le_two
    linarith
  refine (integral_fixAngles Pᶜ (hcF.mul hcA)).trans_le ?_
  rw [integral_fixAngles Pᶜ hcA]
  have hj {G : (I → Circle) → ℝ} (hG : Continuous G) :
      Integrable (fun w => ∫ y, G (fix w y) ∂XY.product I) (XY.product I) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact LayerBridge.Twist.continuous_pinned Pᶜ hG
  exact integral_mono (hj (hcF.mul hcA)) (hj hcA) hi

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
