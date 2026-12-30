module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.Floor

/-! Tables over the legal families of one period for all widths together, and
the value of an arbitrary family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

/-- The width of a table as a discrete parameter. All widths are treated
at once, so that every bound is uniform in the width. -/
def Width := ℝ

instance : MeasurableSpace Width := ⊤

def Width.val (u : Width) : ℝ := u

theorem Width.measurable_val : Measurable Width.val := measurable_from_top

variable {A B b C : ℝ} {P : Type*} [MeasurableSpace P]

/-- The period which contains the breadth of a family. -/
def period (B b : ℝ) (w : Family) : ℤ := ⌊Real.logb b (breadth B w.2)⌋

/-- A dilation by a power of the period. -/
def step (b : ℝ) (hb : 0 < b) (p : ℤ) : Spacing := ⟨b^p,zpow_pos hb p⟩

/-- The labels of the table: the legal families whose breadth lies in one
period. -/
abbrev Index (A B b : ℝ) := {w : Family // Legal A B w.2 ∧ 1 ≤ breadth B w.2 ∧ breadth B w.2 < b}

/-- Tables of all widths. -/
abbrev Sheet (A B b : ℝ) := Table.Map (Width × Index A B b)

/-- Bring a family into the reference period. -/
def shrink (B b : ℝ) (hb : 0 < b) (w : Family) : Family :=
  ⟨w.1,Item.scale (step b hb (-period B b w)) ∘ w.2⟩

theorem shrink_breadth (hB : 1 ≤ B) (hb : 1 < b) {w : Family} (hw : w.1 ≠ 0) :
    1 ≤ breadth B (shrink B b (zero_lt_one.trans hb) w).2 ∧
      breadth B (shrink B b (zero_lt_one.trans hb) w).2 < b := by
  have hb₀ := zero_lt_one.trans hb
  have : Nonempty (Fin w.1) := ⟨⟨0,Nat.pos_of_ne_zero hw⟩⟩
  have hd := breadth_pos hB w.2
  have h₁ := Int.floor_le (Real.logb b (breadth B w.2))
  have h₂ := Int.lt_floor_add_one (Real.logb b (breadth B w.2))
  rw [Real.le_logb_iff_rpow_le hb hd,Real.rpow_intCast] at h₁
  rw [Real.logb_lt_iff_lt_rpow hb hd] at h₂
  have h₃ : b^((period B b w : ℝ)+1) = b^(period B b w) * b := by
    rw [Real.rpow_add hb₀,Real.rpow_one,Real.rpow_intCast]
  have hp := zpow_pos hb₀ (period B b w)
  change _ < b^((period B b w : ℝ)+1) at h₂
  rw [h₃] at h₂
  change 1 ≤ breadth B (Item.scale _ ∘ w.2) ∧ breadth B (Item.scale _ ∘ w.2) < b
  rw [breadth_scale]
  change 1 ≤ b^(-period B b w) * _ ∧ b^(-period B b w) * _ < b
  rw [zpow_neg,le_inv_mul_iff₀ hp,mul_one,inv_mul_lt_iff₀ hp]
  exact ⟨h₁,h₂⟩

/-- The weight of a family in the space of width `u`. -/
def load (B C u : ℝ) (w : Family) : ℝ :=
  C^w.1 * markPrice B^(count w.2) * Real.exp (u*expense B w.2)

theorem load_pos (hB : 0 < B) (hC : 0 < C) (u : ℝ) (w : Family) : 0 < load B C u w := by
  unfold load
  have hp := markPrice_pos hB
  positivity

theorem measurable_load (B C : ℝ) : Measurable fun q : ℝ × Family => load B C q.1 q.2 := by
  have h₁ : Measurable fun w : Family => C^w.1 * markPrice B^(count w.2) :=
    measurable_family fun n => (measurable_const (a := C^n)).mul
      ((measurable_from_nat (f := fun m : ℕ => markPrice B^m)).comp measurable_count)
  have h₂ : Measurable fun w : Family => expense B w.2 :=
    measurable_family fun n => measurable_expense B
  exact (h₁.comp measurable_snd).mul (measurable_fst.mul (h₂.comp measurable_snd)).exp

/-- Extend a sheet by zero to all families. -/
def out (T : Sheet A B b) : Width × Family → ℝ :=
  Function.extend (Prod.map id Subtype.val) T 0

theorem injective_index :
    Function.Injective (Prod.map id Subtype.val : Width × Index A B b → Width × Family) :=
  Function.injective_id.prodMap Subtype.val_injective

theorem out_apply (T : Sheet A B b) (u : Width) (w : Index A B b) : out T (u,w.val) = T (u,w) :=
  injective_index.extend_apply T 0 (u,w)

theorem out_bound (T : Sheet A B b) (q : Width × Family) : |out T q| ≤ ‖T‖ := by
  by_cases h : ∃ v : Width × Index A B b, Prod.map id Subtype.val v = q
  · obtain ⟨v,rfl⟩ := h
    rw [out,injective_index.extend_apply]
    exact Table.norm_eval_le T v
  · rw [out,Function.extend_apply' _ _ _ h]
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact norm_nonneg _

theorem out_add (S T : Sheet A B b) (q : Width × Family) : out (S+T) q = out S q + out T q := by
  by_cases h : ∃ v : Width × Index A B b, Prod.map id Subtype.val v = q
  · obtain ⟨v,rfl⟩ := h
    simp only [out,injective_index.extend_apply]
    rfl
  · simp only [out,Function.extend_apply' _ _ _ h]
    exact (add_zero (0:ℝ)).symm

theorem out_smul (a : ℝ) (T : Sheet A B b) (q : Width × Family) : out (a • T) q = a * out T q := by
  by_cases h : ∃ v : Width × Index A B b, Prod.map id Subtype.val v = q
  · obtain ⟨v,rfl⟩ := h
    simp only [out,injective_index.extend_apply]
    rfl
  · simp only [out,Function.extend_apply' _ _ _ h]
    exact (mul_zero a).symm

theorem measurable_period (B b : ℝ) : Measurable (period B b) :=
  measurable_family fun _ =>
    ((Real.measurable_log.comp (measurable_breadth B)).div_const _).floor

theorem measurable_shrink (hb : 0 < b) : Measurable (shrink B b hb) := by
  have h : Measurable fun q : ℤ × Family =>
      (⟨q.2.1,Item.scale (step b hb (-q.1)) ∘ q.2.2⟩ : Family) := by
    refine measurable_from_prod_countable_right fun p => measurable_family fun n => ?_
    refine (measurable_mk n).comp (measurable_pi_iff.mpr fun i => ?_)
    exact (Item.measurable_scale (step b hb (-p))).comp (measurable_pi_apply i)
  exact h.comp ((measurable_period B b).prodMk measurable_id)

theorem measurableSet_index (A B b : ℝ) :
    MeasurableSet {w : Family | Legal A B w.2 ∧ 1 ≤ breadth B w.2 ∧ breadth B w.2 < b} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  exact (measurableSet_legal A B).inter ((measurableSet_le measurable_const (measurable_breadth B)).inter
    (measurableSet_lt (measurable_breadth B) measurable_const))

theorem measurable_out (T : Sheet A B b) : Measurable (out T) :=
  (MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.subtypeVal (measurableSet_index A B b))).measurable_extend
      (Table.measurable T) measurable_const

/-- The value of a family which is read from a sheet. The empty family has
the value one. -/
def value (C : ℝ) (hb : 0 < b) (T : Sheet A B b) (u : Width) (w : Family) : ℝ :=
  if w.1 = 0 then 1 else load B C u.val w * out T (u,shrink B b hb w)

theorem measurable_value (hb : 0 < b) (T : Sheet A B b) :
    Measurable fun q : Width × Family => value C hb T q.1 q.2 := by
  have h₀ : MeasurableSet {q : Width × Family | q.2.1 = 0} := by
    have : Measurable fun w : Family => w.1 := measurable_family fun n => measurable_const
    exact (this.comp measurable_snd) (measurableSet_singleton 0)
  refine Measurable.ite h₀ measurable_const (Measurable.mul ?_ ?_)
  · exact (measurable_load B C).comp ((Width.measurable_val.comp measurable_fst).prodMk measurable_snd)
  · exact (measurable_out T).comp (measurable_fst.prodMk ((measurable_shrink hb).comp measurable_snd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
