module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Base

/-! A price paid at every marked sphere pays in particular for every successive pair on a chain. This produces both sheets with exactly the same geometric constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound)
open MeasureTheory

variable {κ : Type} [Fintype κ] {F : Frame κ} {a Δ : ℝ} {K : Kernel 2} {k : Kit κ}

theorem total_le_count (w : Family) : total w ≤ count w.2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  cases w.2 i with
  | inl _ => exact le_rfl
  | inr _ => exact Nat.le_succ _

theorem initial (h : Sound K Δ k F.protect F.ratio.val) (ha : 1 ≤ a)
    (hp : ∀ w : Family, Legal F.protect F.ratio.val w.2 →
      |a^count w.2 * plot K Δ k F.ratio.val w| ≤
        F.cost^w.1 * markPrice F.ratio.val^(count w.2)) :
    ∀ hg : Diagram.Weight.Bound F.cost (fun ω : Diagram.Graph F.protect F.ratio.val =>
      Mobius.Table.diagram K Δ k F.ratio.val ω.2.val),
    ∃ t : Gain F (baseline F.period h F.cost_pos hg), t.a = a := by
  intro hg
  let y (q : Width × Index F.protect F.ratio.val F.period) :=
    boost a (plot K Δ k F.ratio.val) q.2.val / load F.ratio.val F.cost (max 0 q.1.val) q.2.val
  have hy : Measurable y :=
    ((((measurable_from_nat (f := fun i => a^i)).comp measurable_total).comp
      (measurable_subtypeVal.comp measurable_snd)).mul
      ((measurable_plot h).comp ((measurable_subtypeVal.comp measurable_snd).subtype_mk
        (p := fun w : Family => Legal F.protect F.ratio.val w.2) (h := fun q => q.2.property.1)))).div
      ((measurable_load F.ratio.val F.cost).comp
        ((measurable_const.max (Width.measurable_val.comp measurable_fst)).prodMk
          (measurable_subtypeVal.comp measurable_snd)))
  have h₀ := zero_lt_one.trans_le ha
  have hb (q) : ‖y q‖ ≤ 1 := by
    unfold y
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (load_pos h.pos F.cost_pos _ _),
      div_le_one (load_pos h.pos F.cost_pos _ _)]
    have he := hp q.2.val q.2.property.1
    rw [abs_mul,abs_of_pos (pow_pos h₀ _)] at he
    rw [boost,abs_mul,abs_of_pos (pow_pos h₀ _)]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (total_le_count _))
      (abs_nonneg _)).trans he).trans (le_mul_of_one_le_right
        (mul_nonneg (pow_nonneg F.cost_pos.le _) (pow_nonneg (markPrice_pos h.pos).le _))
        (Real.one_le_exp (mul_nonneg (le_max_left _ _) (zero_le_one.trans (expense_nonneg _ _)))))
  let T : F.Tables := Table.ofBound y hy 1 hb
  refine ⟨⟨a,ha,T,?_⟩,rfl⟩
  ext q
  change (a⁻¹)^total q.2.val * y q = _
  unfold y
  rw [boost,← mul_div_assoc,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ h₀.ne')]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
