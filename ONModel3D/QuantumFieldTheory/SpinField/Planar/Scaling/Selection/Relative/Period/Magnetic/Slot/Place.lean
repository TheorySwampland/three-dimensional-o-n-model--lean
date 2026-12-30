module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate and shrink a local diagram inside a cell. Translation
preserves the cost, while the scaling price has a single power of
the scale independent of the number of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement

open MeasureTheory Network Network.Flow
open Network.Flow.Slot (price size shrinkBy ValidLocal Local)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)

variable {κ : Type} {F : Frame κ} {u v η : ℝ}
    (b : Point 2) (a : Spacing)

def shift : Item → Item :=
  Sum.map (fun x => (x.1+b,x.2)) fun x => (x.1+b,x.2)

theorem center_shift (x : Item) : (shift b x).center = x.center+b := by cases x <;> rfl
theorem marks_shift (x : Item) : (shift b x).marks = x.marks := by cases x <;> rfl
theorem first_shift (x : Item) : (shift b x).first = x.first := by cases x <;> rfl
theorem last_shift (B : ℝ) (x : Item) : (shift b x).last B = x.last B := by cases x <;> rfl
theorem hole_shift (A : ℝ) (x : Item) : (shift b x).hole A = x.hole A := by cases x <;> rfl

theorem measurable_shift : Measurable (shift b) :=
  ((measurable_fst.add_const b).prodMk measurable_snd).sumMap
    ((measurable_fst.add_const b).prodMk measurable_snd)

def translate (w : Family) : Family := ⟨w.1,shift b ∘ w.2⟩

theorem measurable_translate : Measurable (translate b) :=
  measurable_family fun n => (measurable_mk n).comp (measurable_pi_iff.mpr fun i =>
    (measurable_shift b).comp (measurable_pi_apply i))

theorem translate_price (F : Frame κ) (η : ℝ) (w : Family) :
    price F η (translate b w) = price F η w := by
  simp only [price,size,translate,count,gaps,Function.comp_apply,marks_shift,
    first_shift,center_shift,Volume.omega_translate]
  rfl

def place (w : Family) := translate b (shrinkBy a w)

theorem measurable_place : Measurable (place b a) :=
  (measurable_translate b).comp (Flow.Slot.measurable_shrinkBy a)

theorem legal_place {A B : ℝ} {w : Family} (h : Legal A B w.2) :
    Legal A B (place b a w).2 := by
  have hs : Legal A B (shrinkBy a w).2 := (legal_scale _ _).mpr h
  intro i j hij
  change Free A B (shift b ((shrinkBy a w).2 i)) (shift b ((shrinkBy a w).2 j))
  simpa only [Free,Apart,Within,center_shift,
    last_shift,hole_shift,add_sub_add_right_eq_sub] using hs hij

theorem tuned_place {w : Family} {p : ℤ} (ha : a.val = F.period^p) (h : F.Tuned w) :
    F.Tuned (place b a w) := by
  intro i
  change F.period ^ F.octave (shift b ((shrinkBy a w).2 i)).first =
    (shift b ((shrinkBy a w).2 i)).first
  rw [first_shift]
  exact Flow.Slot.tuned_shrink F ha h i

def loss (F : Frame κ) (η : ℝ) := η * (gapRate F.ratio.val * (8*unitVolume))

theorem loss_nonneg (F : Frame κ) (hη : 0 ≤ η) : 0 ≤ loss F η :=
  mul_nonneg hη (mul_nonneg (gapRate_pos _).le (mul_nonneg (by norm_num) unitVolume_pos.le))

theorem place_price {w : Family} (hw : ValidLocal F u w) (hA : 1 ≤ F.protect)
    (hu : u < 1/2) (hη : 0 ≤ η) (ha : a.val ≤ 1) :
    price F η (place b a w) ≤ a.val^(-loss F η) * price F η w := by
  have hg := Flow.Slot.gaps_shrink_le hw hA hu ha
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg (gapRate_pos F.ratio.val).le) hη
  have hc : count (shrinkBy a w).2 = count w.2 := count_scale _ _
  have he : η * size F (shrinkBy a w) ≤ Real.log a.val * (-loss F η) + η * size F w := by
    rw [Real.log_inv] at h
    rw [size,size,hc,show ((shrinkBy a w).1:ℝ) = (w.1:ℝ) from rfl,loss]
    linarith only [h]
  have hr := Real.exp_le_exp.mpr he
  rw [Real.exp_add,← Real.rpow_def_of_pos a.property] at hr
  rw [place,translate_price,price,price,hc,show F.cost^(shrinkBy a w).1 = F.cost^w.1 from rfl,
    mul_left_comm (a.val ^ (-loss F η))]
  have hC := F.cost_pos
  have hB := markPrice_pos F.ratio.property
  exact mul_le_mul_of_nonneg_left hr (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement
end
