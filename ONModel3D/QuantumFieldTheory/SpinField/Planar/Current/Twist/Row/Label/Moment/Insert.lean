module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Mark
import Mathlib.Tactic.Positivity

/-! An odd product on a specified ordinary path can be charged to
an integer sector while the other labels remain in the terminal
graph. The statement includes a second ordinary dipole as background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge Chain Sector
open Occupation (unit counts marked active marked_nonneg marked_bound_at sum_unit)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (y a : I) (L : List I) (p n : I → ℕ)

theorem mark_background (hq : 0 ≤ q) (hu : q ≤ 1) :
    see G q y a (fun r => marks q L r * residual G r p n) ≤
      active y (marked G L) (p + unit a) n q / vacuum G q := by
  let F r := marks q L r * residual G r p n
  have hf : Continuous F := (continuous_marks ..).mul (continuous_residual ..)
  have ht : Measurable (fun t : History I => F (t 0)) :=
    hf.measurable.comp (measurable_pi_apply 0)
  have hh : 0 ≤ᵐ[Marked.law G q y a] (fun t => F (t 0)) :=
    (Marked.law_bound G y a hq).mono fun _ h =>
      mul_nonneg (marks_nonneg h.2 _) (residual_nonneg ..)
  have hA : 0 ≤ active y (marked G L) (p + unit a) n q :=
    add_nonneg (marked_nonneg G hq hu _ _ _) (marked_nonneg G hq hu _ _ _)
  change (∫ t, F (t 0) ∂Marked.law G q y a) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hh ht.aestronglyMeasurable,
    Marked.law_eval G q y a ht.ennreal_ofReal, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (vacuum_pos _ _).le]
  refine div_le_div_of_nonneg_right ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal hA)) (vacuum_pos _ _).le
  rw [← marked_identity G y L (p + unit a) n hq hu]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun b => ∫⁻ t, ENNReal.ofReal (Occupation.close b (marked G L) (p + unit a) n (t 0))
      ∂Walk.paths G y b (initial q)) (fun _ _ => zero_le) (Finset.mem_univ a))
  refine lintegral_mono_ae ?_
  filter_upwards [Walk.paths_bound G y a (h := initial q) hq] with t ht
  have hq' : t 0 ≤ q := ht.2
  rw [← ENNReal.ofReal_mul (vacuum_pos _ _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold F
  rw [mul_left_comm, ← tagged_eq]
  exact (marked_lower G L p n ht.1 hq' hu).trans
    (close_at G a L p n ht.1 (hq'.trans hu))

theorem odd_background (hq : 0 ≤ q) (hu : q ≤ 1) (hn : ∑ i, p i = ∑ i, n i)
    (ho : Odd L.length) (hl : ∀ x ∈ L, q x = 1) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X Y, L.Perm (X++Y) → X.length = Y.length+1 →
      residual G q ((p + unit a + unit y) + counts Y) (n + counts X) ≤ B) :
    see G q y a (fun r => marks q L r * residual G r p n) ≤ B := by
  refine (mark_background G y a L p n hq hu).trans ((div_le_iff₀ (vacuum_pos _ _)).mpr ?_)
  rw [active, ContinuousMap.add_apply]
  have hz : marked G L (p + unit a) (n + unit y) q ≤ 0 := by
    refine marked_bound_at G hq L hl _ _ le_rfl fun X Y hp he => ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_unit, hn] at he
    have he' := hp.length_eq
    rw [List.length_append] at he'
    obtain ⟨k,hk⟩ := ho
    omega
  refine add_le_of_le_of_nonpos ?_ hz
  refine marked_bound_at G hq L hl _ _ (mul_nonneg hB (vacuum_pos _ _).le) fun X Y hp he => ?_
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_unit, hn] at he
  have he' := h Y X (hp.trans List.perm_append_comm) (by omega)
  change tagged G q _ _ ≤ _
  rw [tagged_eq, mul_comm B]
  exact mul_le_mul_of_nonneg_left he' (vacuum_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
