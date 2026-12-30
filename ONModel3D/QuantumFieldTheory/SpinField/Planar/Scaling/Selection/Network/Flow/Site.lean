module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Readings at families which depend on a parameter. They are affine in the
table, with bounds which hold for all widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set

variable {A B b C K : ℝ} {P : Type*} [MeasurableSpace P]

/-- Families and factors which depend on a parameter. The factor pays the
weight of the family. -/
structure Site (B C K : ℝ) (P : Type*) [MeasurableSpace P] where
  width : P → Width
  family : P → Family
  factor : P → ℝ
  width_measurable : Measurable width
  family_measurable : Measurable family
  factor_measurable : Measurable factor
  nonneg : 0 ≤ K
  positive : ∀ p, 0 ≤ (width p).val
  pays : ∀ p, |factor p| * load B C (width p).val (family p) ≤ K

namespace Site

variable (s : Site B C K P)

theorem measurable_empty : MeasurableSet {p : P | (s.family p).1 = 0} := by
  have : Measurable fun w : Family => w.1 := measurable_family fun _ => measurable_const
  exact (this.comp s.family_measurable) (measurableSet_singleton 0)

/-- An empty family has a weight of at least one. -/
theorem small (p : P) (h : (s.family p).1 = 0) : |s.factor p| ≤ K := by
  refine le_trans ?_ (s.pays p)
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  have : IsEmpty (Fin (s.family p).1) := by rw [h]; exact Fin.isEmpty'
  have h₁ : count (s.family p).2 = 0 := Finset.sum_of_isEmpty _
  have h₂ := expense_nonneg B (s.family p).2
  have h₃ : C^(s.family p).1 = 1 := by rw [h,pow_zero]
  rw [load,h₁,h₃,pow_zero,one_mul,one_mul]
  exact Real.one_le_exp (mul_nonneg (s.positive p) (zero_le_one.trans h₂))

/-- The part of a reading which does not depend on the table. -/
def base : Table.Map P := by
  classical
  exact Table.ofBound (fun p => if (s.family p).1 = 0 then s.factor p else 0)
    (Measurable.ite s.measurable_empty s.factor_measurable measurable_const) K fun p => by
      split_ifs with h
      · exact s.small p h
      · rw [norm_zero]; exact s.nonneg

theorem linear_bound (hB : 0 < B) (hC : 0 < C) (hb : 0 < b) (T : Sheet A B b) (p : P) :
    ‖(if (s.family p).1 = 0 then 0 else s.factor p *
      (load B C (s.width p).val (s.family p) * out T (s.width p,shrink B b hb (s.family p))))‖ ≤
        K * ‖T‖ := by
  split_ifs
  · rw [norm_zero]; exact mul_nonneg s.nonneg (norm_nonneg T)
  · rw [Real.norm_eq_abs,← mul_assoc,abs_mul,abs_mul,abs_of_pos (load_pos hB hC _ _)]
    exact mul_le_mul (s.pays p) (out_bound T _) (abs_nonneg _) s.nonneg

/-- The part of a reading which is linear in the table. -/
def linear (hB : 0 < B) (hC : 0 < C) (hb : 0 < b) : Sheet A B b →L[ℝ] Table.Map P :=
  LinearMap.mkContinuous
    { toFun := fun T => Table.ofBound (fun p => if (s.family p).1 = 0 then 0 else s.factor p *
          (load B C (s.width p).val (s.family p) * out T (s.width p,shrink B b hb (s.family p))))
        (Measurable.ite s.measurable_empty measurable_const (s.factor_measurable.mul
          (((measurable_load B C).comp ((Width.measurable_val.comp s.width_measurable).prodMk
            s.family_measurable)).mul ((measurable_out T).comp (s.width_measurable.prodMk
              ((measurable_shrink hb).comp s.family_measurable)))))) (K * ‖T‖)
        (s.linear_bound hB hC hb T)
      map_add' := fun S T => by
        ext p
        change (if (s.family p).1 = 0 then (0:ℝ) else _) = (if (s.family p).1 = 0 then (0:ℝ) else _) +
          if (s.family p).1 = 0 then (0:ℝ) else _
        split_ifs
        · exact (add_zero _).symm
        · rw [out_add,mul_add,mul_add]
      map_smul' := fun a T => by
        ext p
        change (if (s.family p).1 = 0 then (0:ℝ) else _) = a * if (s.family p).1 = 0 then (0:ℝ) else _
        split_ifs
        · exact (mul_zero a).symm
        · rw [out_smul,mul_left_comm _ a,mul_left_comm _ a] } K fun T =>
    (Table.norm_le (mul_nonneg s.nonneg (norm_nonneg T))).mpr (s.linear_bound hB hC hb T)

/-- Read a sheet at all parameters. -/
def read (hB : 0 < B) (hC : 0 < C) (hb : 0 < b) (T : Sheet A B b) : Table.Map P :=
  s.base + s.linear hB hC hb T

theorem read_apply (hB : 0 < B) (hC : 0 < C) (hb : 0 < b) (T : Sheet A B b) (p : P) :
    s.read hB hC hb T p = s.factor p * value C hb T (s.width p) (s.family p) := by
  change (if (s.family p).1 = 0 then s.factor p else 0) + (if (s.family p).1 = 0 then (0:ℝ) else _) =
    s.factor p * if (s.family p).1 = 0 then 1 else _
  split_ifs
  · rw [add_zero,mul_one]
  · rw [zero_add]
    rfl

theorem read_analytic (hB : 0 < B) (hC : 0 < C) (hb : 0 < b) (T : Sheet A B b) :
    AnalyticAt ℝ (s.read hB hC hb : Sheet A B b → Table.Map P) T :=
  analyticAt_const.add ((s.linear (A := A) hB hC hb).analyticAt T)

/-- The new family costs at most a bounded amount more than the old one. The
condition does not depend on the width. -/
def Near (B C L : ℝ) (old new : Family) : Prop :=
  C^new.1 * markPrice B^(count new.2) ≤ Real.exp L * (C^old.1 * markPrice B^(count old.2)) ∧
    expense B new.2 ≤ expense B old.2 + L

theorem Near.load {L u : ℝ} {old new : Family} (h : Near B C L old new) (hB : 0 < B) (hC : 0 < C)
    (hL : 0 ≤ L) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    Flow.load B C u new ≤ Real.exp (2*L) * Flow.load B C u old := by
  have hp := markPrice_pos hB
  have h₁ : Real.exp (u*expense B new.2) ≤ Real.exp L * Real.exp (u*expense B old.2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left h.2 hu
    have h₂ := mul_le_mul_of_nonneg_right hu₁ hL
    linarith only [this,h₂]
  calc
    _ ≤ (Real.exp L * (C^old.1 * markPrice B^(count old.2))) *
        (Real.exp L * Real.exp (u*expense B old.2)) :=
      mul_le_mul h.1 h₁ (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [two_mul,Real.exp_add,Flow.load]
      ring

theorem measurableSet_near (B C L : ℝ) : MeasurableSet {q : Family × Family | Near B C L q.1 q.2} := by
  have h₁ : Measurable fun w : Family => C^w.1 * markPrice B^(count w.2) :=
    measurable_family fun n => (measurable_const (a := C^n)).mul
      ((measurable_from_nat (f := fun m : ℕ => markPrice B^m)).comp measurable_count)
  have h₂ : Measurable fun w : Family => expense B w.2 :=
    measurable_family fun n => measurable_expense B
  exact (measurableSet_le (h₁.comp measurable_snd) ((h₁.comp measurable_fst).const_mul _)).inter
    (measurableSet_le (h₂.comp measurable_snd) ((h₂.comp measurable_fst).add_const L))

open scoped Classical in
/-- Read a new family relative to the weight of an old one. Parameters where
the new family costs too much are dropped. -/
def relative (hB : 0 < B) (hC : 0 < C) {L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (width : P → Width)
    (hw : Measurable width) (hw₁ : ∀ p, 0 ≤ (width p).val ∧ (width p).val ≤ 1)
    (old new : P → Family) (ho : Measurable old) (hn : Measurable new) (m : P → ℝ)
    (hm : Measurable m) (hm₁ : ∀ p, |m p| ≤ K) : Site B C (K * Real.exp (2*L)) P where
  width := width
  family := new
  factor p := if Near B C L (old p) (new p) then m p / Flow.load B C (width p).val (old p) else 0
  width_measurable := hw
  family_measurable := hn
  factor_measurable := Measurable.ite ((ho.prodMk hn) (measurableSet_near B C L))
    (hm.div ((measurable_load B C).comp ((Width.measurable_val.comp hw).prodMk ho))) measurable_const
  nonneg := by positivity
  positive p := (hw₁ p).1
  pays p := by
    have hl := load_pos hB hC (width p).val (old p)
    split_ifs with h
    · rw [abs_div,abs_of_pos hl,div_mul_eq_mul_div,div_le_iff₀ hl]
      calc
        _ ≤ K * (Real.exp (2*L) * Flow.load B C (width p).val (old p)) :=
          mul_le_mul (hm₁ p) (h.load hB hC hL (hw₁ p).1 (hw₁ p).2) (load_pos hB hC _ _).le hK
        _ = _ := by ring
    · rw [abs_zero,zero_mul]
      positivity

end Site

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
