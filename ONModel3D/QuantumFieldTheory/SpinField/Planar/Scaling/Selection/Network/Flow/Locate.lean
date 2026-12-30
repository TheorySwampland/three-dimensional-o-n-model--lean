module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Package
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change a reference table at one width. The values of diagrams at this width
follow the changed table, for every width in the same way. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter Chart
open Critical (Spacing)
open scoped Topology

/-- A geometric bound is kept when the variable enters through an affine
contraction. -/
theorem majorant_affine {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Y → Z}
    {o : Y} {x₀ : X} {ρ C : ℝ} (h : Majorant f o ρ C) (hρ : 0 < ρ) (J : X →L[ℝ] Y) (hJ : ‖J‖ ≤ 1) :
    Majorant (fun x => f (o + J (x - x₀))) x₀ ρ C := by
  obtain ⟨p,hp,hc⟩ := h
  have hJ' : ‖J‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hJ
  refine ⟨p.compContinuousLinearMap J,⟨?_,hp.r_pos,fun {y} hy => ?_⟩,fun n => ?_⟩
  · refine hp.r_le.trans (le_trans ?_ (p.div_le_radius_compContinuousLinearMap J))
    calc
      p.radius = p.radius / 1 := (div_one _).symm
      _ ≤ _ := ENNReal.div_le_div_left hJ' _
  · have hy' : J y ∈ Metric.eball (0 : Y) (ENNReal.ofReal ρ) := by
      rw [Metric.mem_eball,edist_dist,dist_zero_right] at hy ⊢
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hy
      exact (J.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hJ)
    have := hp.hasSum hy'
    change HasSum _ (f (o + J (x₀ + y - x₀)))
    rw [add_sub_cancel_left]
    exact this
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hc n)
    refine (p.norm_compContinuousLinearMap_le J _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg J) hJ)

namespace Frame

variable {κ : Type*} (F : Frame κ) (o : F.Tables)

/-- The part of a table at one width. -/
def slice (u : Width) : Table.Map F.Tone :=
  Table.ofBound (fun w => o (u,w.val)) ((Table.measurable o).comp
    (measurable_const.prodMk measurable_subtypeVal)) ‖o‖ fun _ => Table.norm_eval_le o _

/-- Replace a table at one width. -/
def put (u : Width) (x : Table.Map F.Tone) : F.Tables := o + F.inject u (x - F.slice o u)

theorem put_slice (u : Width) : F.put o u (F.slice o u) = o := by
  rw [put,sub_self,map_zero,add_zero]

theorem put_distance (u : Width) (x : Table.Map F.Tone) : ‖F.put o u x - o‖ ≤ ‖x - F.slice o u‖ := by
  rw [put,add_sub_cancel_left]
  exact ((F.inject u).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (F.inject_norm u))

theorem put_apply (u : Width) (x : Table.Map F.Tone) (w : F.Tone) : F.put o u x (u,w.val) = x w := by
  change o (u,w.val) + F.inject u (x - F.slice o u) (u,w.val) = x w
  rw [F.inject_apply]
  exact add_sub_cancel _ _

theorem out_put (u : Width) (x : Table.Map F.Tone) {w : Family} (h : ¬ ∃ t : F.Tone, t.val.val = w) :
    out (F.put o u x) (u,w) = out o (u,w) := by
  rw [put,out_add]
  have h₀ : out (F.inject u (x - F.slice o u)) (u,w) = 0 := by
    by_cases hw : ∃ v : Index F.protect F.ratio.val F.period, v.val = w
    · obtain ⟨v,rfl⟩ := hw
      rw [out_apply]
      refine F.inject_other u _ ?_
      rintro ⟨t,ht⟩
      exact h ⟨t,congrArg Subtype.val (congrArg Prod.snd ht)⟩
    · refine Function.extend_apply' _ _ _ ?_
      rintro ⟨q,hq⟩
      exact hw ⟨q.2,congrArg Prod.snd hq⟩
  rw [h₀,add_zero]

/-- Change of the width of a table. -/
def widen (u v : ℝ) : Table.Map F.Tone →L[ℝ] Table.Map F.Tone :=
  Table.relax F.size F.size_nonneg F.measurable_tone u v

variable {o} {V : Family → ℝ}

theorem load_shift (u v : ℝ) {w : Family} (t : F.Tone)
    (ht : t.val.val = shrink F.ratio.val F.period F.period_pos w) :
    load F.ratio.val F.cost v w * Real.exp (-(v-u) * F.size t) = load F.ratio.val F.cost u w := by
  have h : F.size t = expense F.ratio.val w.2 := by
    have h₁ : F.size t = expense F.ratio.val (shrink F.ratio.val F.period F.period_pos w).2 := by
      unfold size
      rw [ht]
    exact h₁.trans (expense_scale _ _)
  rw [h,load,load,mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- The values at one width agree with the values of the relaxed table at a
larger width. -/
theorem value_put (hV : Steady F.cost F.period_pos o V) (u v : Wide) (huv : u.val ≤ v.val)
    (x : Table.Map F.Tone) : value F.cost F.period_pos (F.put o u.width x) u.width =
      value F.cost F.period_pos (F.put o v.width (F.widen u.val v.val x)) v.width := by
  funext w
  unfold value
  split_ifs with h₀
  · rfl
  by_cases h : ∃ t : F.Tone, t.val.val = shrink F.ratio.val F.period F.period_pos w
  · obtain ⟨t,ht⟩ := h
    rw [← ht,out_apply,out_apply,F.put_apply,F.put_apply]
    change load F.ratio.val F.cost u.val w * x t = load F.ratio.val F.cost v.val w * F.widen _ _ x t
    rw [widen,Table.relax_apply_of_le _ _ _ huv,← mul_assoc,F.load_shift _ _ t ht]
  · rw [F.out_put o _ _ h,F.out_put o _ _ h]
    have h₁ := congrFun (hV u) w
    have h₂ := congrFun (hV v) w
    rw [value,ite_eq_right h₀] at h₁ h₂
    exact h₁.trans h₂.symm

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
