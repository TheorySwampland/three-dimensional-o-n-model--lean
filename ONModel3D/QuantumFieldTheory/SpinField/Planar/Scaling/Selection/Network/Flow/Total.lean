module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Locate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! The response as a family of maps between tables of different widths. It
loses the difference of the widths once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter Chart
open Critical (Spacing)
open scoped Topology

theorem scale_one (h : (0:ℝ) < 1) (x : Item) : x.scale ⟨1,h⟩ = x := by
  cases x with
  | inl x => exact congrArg Sum.inl (Prod.ext (one_smul ℝ _) (Prod.ext (Subtype.ext (one_mul _)) rfl))
  | inr x => exact congrArg Sum.inr (Prod.ext (one_smul ℝ _) (Prod.ext (Subtype.ext (one_mul _)) rfl))

/-- A label lies in the reference period already. -/
theorem shrink_label {A B b : ℝ} (hb : 0 < b) (hb₁ : 1 < b) (w : Index A B b) :
    shrink B b hb w.val = w.val := by
  have h₁ := w.property.2
  have hp : period B b w.val = 0 := by
    refine Int.floor_eq_zero_iff.mpr ⟨Real.logb_nonneg hb₁ h₁.1,?_⟩
    exact (Real.logb_lt_iff_lt_rpow hb₁ (zero_lt_one.trans_le h₁.1)).mpr
      (h₁.2.trans_eq (Real.rpow_one b).symm)
  have hs : step b hb (-period B b w.val) = ⟨1,one_pos⟩ := Subtype.ext (by
    change b^(-period B b w.val) = 1
    rw [hp,neg_zero,zpow_zero])
  change (⟨w.val.1,Item.scale (step b hb (-period B b w.val)) ∘ w.val.2⟩ : Family) = _
  rw [hs]
  exact Sigma.ext rfl (heq_of_eq (funext fun i => scale_one one_pos _))

theorem label_nonempty {A B b : ℝ} (w : Index A B b) : w.val.1 ≠ 0 := by
  intro h
  have : IsEmpty (Fin w.val.1) := by rw [h]; exact Fin.isEmpty'
  have h₁ : breadth B w.val.2 ≤ 0 := breadth_le le_rfl (fun i => isEmptyElim i) fun i => isEmptyElim i
  linarith only [h₁,w.property.2.1]

namespace Frame

variable {κ : Type*} (F : Frame κ) {o : F.Tables} {V : Family → ℝ} {r : ℕ}

theorem value_label (o : F.Tables) (u : Width) (t : F.Tone) : value F.cost F.period_pos o u t.val.val =
    load F.ratio.val F.cost u.val t.val.val * o (u,t.val) := by
  rw [value,ite_eq_right (label_nonempty t.val),shrink_label F.period_pos F.period_gt,out_apply]

theorem load_tone (u v : ℝ) (t : F.Tone) : load F.ratio.val F.cost v t.val.val *
    Real.exp (-(v-u) * F.size t) = load F.ratio.val F.cost u t.val.val :=
  F.load_shift u v t (shrink_label F.period_pos F.period_gt t.val).symm

/-- The reference tables of all widths are one table. -/
theorem slice_widen (hV : Steady F.cost F.period_pos o V) (u v : Wide) (huv : u.val ≤ v.val) :
    F.widen u.val v.val (F.slice o u.width) = F.slice o v.width := by
  ext t
  have h₁ := congrFun (hV u) t.val.val
  have h₂ := congrFun (hV v) t.val.val
  rw [F.value_label] at h₁ h₂
  have hl := (load_pos F.ratio.property F.cost_pos v.val t.val.val).ne'
  refine mul_left_cancel₀ hl ?_
  change load _ _ v.val _ * F.widen _ _ (F.slice o u.width) t = load _ _ v.val _ * o (v.width,t.val)
  rw [widen,Table.relax_apply_of_le _ _ _ huv,← mul_assoc,F.load_tone]
  exact h₁.trans h₂.symm

/-- One factor of the size, paid by the loss of the width. -/
def damp (u v : ℝ) (t : F.Tone) : ℝ := F.size t * Real.exp (-(v-u) * F.size t)

theorem damp_bound {u v : ℝ} (h : u < v) (t : F.Tone) : |F.damp u v t| ≤ 1/(v-u) := by
  have hd := sub_pos.mpr h
  have hs := F.size_nonneg t
  rw [damp,abs_of_nonneg (mul_nonneg hs (Real.exp_pos _).le),le_div_iff₀ hd,neg_mul,Real.exp_neg]
  have h₁ := Real.add_one_le_exp ((v-u) * F.size t)
  have h₂ := Real.exp_pos ((v-u) * F.size t)
  rw [mul_right_comm,← div_eq_mul_inv,div_le_one h₂]
  linarith only [h₁]

theorem measurable_damp (u v : ℝ) : Measurable (F.damp u v) :=
  F.measurable_tone.mul (F.measurable_tone.const_mul _).exp

/-- Read the response of the labels at one width and pay with the width. -/
def emit (r : ℕ) (u : Wide) {v : ℝ} (h : u.val < v) :
    Table.Map (Wide × (Family × Fin r)) →L[ℝ] (Fin r → ℝ) →L[ℝ] Table.Map F.Tone :=
  ∑ l, (StrongDual.smulRightL ℝ (Fin r → ℝ) (Table.Map F.Tone)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) l)).comp
      (pullback (fun t : F.Tone => (u,(t.val.val,l))) (measurable_const.prodMk
        ((measurable_subtypeVal.comp measurable_subtypeVal).prodMk measurable_const))
        (F.damp u.val v) (F.measurable_damp _ _) (one_div_pos.mpr (sub_pos.mpr h)).le
          (F.damp_bound h))

theorem emit_apply (u : Wide) {v : ℝ} (h : u.val < v) (T : Table.Map (Wide × (Family × Fin r)))
    (g : Fin r → ℝ) (t : F.Tone) :
    F.emit r u h T g t = ∑ l, g l * (F.damp u.val v t * T (u,(t.val.val,l))) := by
  rw [emit,_root_.sum_apply,_root_.sum_apply]
  exact map_sum (Table.eval t) _ _

theorem emit_norm (u : Wide) {v : ℝ} (h : u.val < v) : ‖F.emit r u h‖ ≤ r/(v-u.val) := by
  have hd := sub_pos.mpr h
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun T g => ?_
  refine (Table.norm_le (by positivity)).mpr fun t => ?_
  rw [F.emit_apply]
  calc
    _ ≤ ∑ _ : Fin r, ‖g‖ * (1/(v-u.val) * ‖T‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul,norm_mul]
      exact mul_le_mul (norm_le_pi_norm g l) (mul_le_mul (F.damp_bound h t)
        (Table.norm_eval_le T _) (norm_nonneg _) (by positivity)) (by positivity) (norm_nonneg g)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
