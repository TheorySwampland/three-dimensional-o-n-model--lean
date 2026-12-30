module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An inner arm shrinks a protected family and supplies the intervening marked spheres. It remains a legal local family on the period lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open MeasureTheory

variable {κ : Type} (F : Frame κ) {u : ℝ} {w : Family}

/-- The inverse of the `n`th power of the long ratio. -/
def scale (n : ℕ) : Spacing := F.finer (F.long*n)

theorem scale_val (n : ℕ) : (scale F n).val = (F.ratio.val^n)⁻¹ := by
  change (F.period^(F.long*n))⁻¹ = _
  rw [pow_mul]
  rfl

theorem scale_le_one (n : ℕ) : (scale F n).val ≤ 1 := by
  rw [scale_val]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge)

theorem scale_lattice (n : ℕ) : (scale F n).val = F.period^(-((F.long*n:ℕ):ℤ)) := by
  rw [zpow_neg,zpow_natCast]
  rfl

theorem tuned_of_power {x : ℝ} {p : ℤ} (h : x = F.period^p) : F.period^F.octave x = x := by
  have hp : Real.logb F.period (F.period ^ p) = p := by
    rw [← Real.rpow_intCast,Real.logb_rpow F.period_pos F.period_gt.ne']
  rw [h,Frame.octave,hp,Int.floor_intCast]

theorem tuned_shrink {a : Spacing} {p : ℤ} (ha : a.val = F.period^p) (hw : F.Tuned w) :
    F.Tuned (shrinkBy a w) := by
  intro i
  refine tuned_of_power F (p := p + F.octave (w.2 i).first) ?_
  change (Item.scale a (w.2 i)).first = _
  rw [Item.first_scale,ha,zpow_add₀ F.period_pos.ne']
  exact congrArg (F.period^p * ·) (hw i).symm

theorem tuned_join {v : Family} (hv : F.Tuned v) (hw : F.Tuned w) : F.Tuned (join v w) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [join,Fin.append_left] using hv i
  | right i => simpa only [join,Fin.append_right] using hw i

/-- The family at distance `n+1` from the initial scales. -/
def arm (n : ℕ) (w : Family) : Family :=
  join (Flow.ring (0,scale F n) n) (shrinkBy (scale F (n+1)) w)

theorem measurable_arm (n : ℕ) : Measurable (arm F n) :=
  measurable_join.comp (measurable_const.prodMk (measurable_shrinkBy _))

theorem tuned_arm (n : ℕ) (hw : F.Tuned w) : F.Tuned (arm F n w) := by
  refine tuned_join F ?_ (tuned_shrink F (scale_lattice F _) hw)
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact fun _ => tuned_of_power F (scale_lattice F _)

section

variable {F} (h : Fit F) (hu : u < 1/2) (hw : ValidLocal F u w)

include h hu hw

theorem legal_arm (n : ℕ) : Legal F.protect F.ratio.val (arm F n w).2 := by
  have hB : 0 < F.ratio.val := F.ratio.property
  refine Legal.join (legal_ring _ _ _ _) ((legal_scale _ _).mpr hw.1) ?_
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro _ i
    refine Or.inr (Or.inr ?_)
    let a := scale F (n+1+1)
    change radius ((Item.scale a (w.2 i)).center - 0) +
      F.protect * (Item.scale a (w.2 i)).last F.ratio.val < (scale F (n+1)).val / F.protect
    rw [sub_zero,Item.center_scale,Item.last_scale,Stress.Geometry.radius_smul a.property.le,
      mul_left_comm F.protect,← mul_add]
    refine (mul_lt_mul_of_pos_left (hw.unit h.one hu i) a.property).trans_le ?_
    unfold a
    rw [mul_one,scale_val,scale_val,pow_succ,mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h.pos h.ratio_ge) (by positivity)

theorem valid_arm (hu' : 1/3 ≤ u) (n : ℕ) : ValidLocal F u (arm F n w) := by
  refine ⟨legal_arm h hu hw n,tuned_arm F n hw.2.1,fun i => ?_⟩
  cases i using Fin.addCases with
  | left i =>
    simp only [arm,join,Fin.append_left]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      change ‖(0 : Point 2)‖ + F.protect * ((scale F (n+1)).val * F.ratio.val^n) < u
      have hB : 0 < F.ratio.val := F.ratio.property
      have ha : 3 * F.protect < F.ratio.val := by nlinarith only [h.protect,h.ratio]
      rw [norm_zero,zero_add,scale_val,pow_succ,mul_inv,mul_right_comm,
        inv_mul_cancel₀ (pow_pos hB _).ne',one_mul,← div_eq_mul_inv]
      refine lt_of_lt_of_le ?_ hu'
      rw [div_lt_iff₀ hB]
      linarith only [ha]
  | right i =>
    simp only [arm,join,Fin.append_right]
    let a := scale F (n+1)
    change ‖(Item.scale a (w.2 i)).center‖ + F.protect * (Item.scale a (w.2 i)).last F.ratio.val < u
    rw [Item.center_scale,Item.last_scale,norm_smul_of_nonneg a.property.le,
      mul_left_comm F.protect,← mul_add]
    exact (mul_lt_mul_of_pos_left (hw.2.2 i) a.property).trans_le
      (mul_le_of_le_one_left (by linarith only [hu']) (scale_le_one F _))

end

/-- The arm as a measurable self-map of local labels. -/
def armLabel {F : Frame κ} {u : ℝ} (h : Fit F) (hu : u < 1/2) (hu' : 1/3 ≤ u) (n : ℕ) :
    Local F u → Local F u := fun x => ⟨arm F n x.val,valid_arm h hu x.property hu' n⟩

theorem measurable_armLabel {F : Frame κ} (h : Fit F) (hu : u < 1/2) (hu' : 1/3 ≤ u) (n : ℕ) :
    Measurable (armLabel h hu hu' n) :=
  ((measurable_arm F n).comp measurable_subtypeVal).subtype_mk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
