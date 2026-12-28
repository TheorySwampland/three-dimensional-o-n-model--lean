module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Price
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Tauto

/-! The admissible order of the centers is recorded as the tuple
is traversed from left to right. Only the final radii enter the
product under the product measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

def finish (S : Finset E) (x : Fin n → E) := S ∪ Finset.univ.image x

def Legal (c : ℝ) (S : Finset E) : ∀ {n : ℕ}, (Fin n → E) → Prop
  | 0, _ => True
  | _n+1, x => Admits c S (x 0) ∧ Legal c (insert (x 0) S) (Fin.tail x)

def table (c : ℝ) (S : Finset E) (x : Fin n → E) : ℝ≥0∞ :=
  if Legal c S x then ENNReal.ofReal (price (finish S x)) else 0

omit [NormedAddCommGroup E] in
theorem finish_cons (S : Finset E) (y : E) (x : Fin n → E) :
    finish S (Fin.cons y x) = finish (insert y S) x := by
  ext z
  simp only [finish,Finset.mem_union,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,
    true_and,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]
  tauto

theorem table_cons (c : ℝ) (S : Finset E) (y : E) (x : Fin n → E) :
    table c S (Fin.cons y x) =
      if Admits c S y then table c (insert y S) x else 0 := by
  rw [table,Legal,Fin.cons_zero,Fin.tail_cons,finish_cons,table]
  split_ifs <;> tauto

theorem table_zero (c : ℝ) (S : Finset E) (x : Fin 0 → E) :
    table c S x = ENNReal.ofReal (price S) := by simp [table,Legal,finish]

variable [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]

def law (ν : Measure E) (n : ℕ) : Measure (Fin n → E) := Measure.pi fun _ => ν

def total (c : ℝ) (S : Finset E) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, table c S x ∂law ν n

omit [IsFiniteMeasure ν] in
theorem total_zero (c : ℝ) (S : Finset E) : total ν c S 0 = ENNReal.ofReal (price S) := by
  simp only [total,law,table_zero,lintegral_const,Measure.pi_empty_univ,mul_one]

theorem total_succ (c : ℝ) (S : Finset E) (n : ℕ) :
    total ν c S (n+1) ≤ ∫⁻ y, if Admits c S y then total ν c (insert y S) n else 0 ∂ν := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
  rw [total,law,← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod_le _).trans (lintegral_mono fun y => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Fin.zero_succAbove,Equiv.coe_fn_mk,cast_eq,table_cons]
  split <;> simp_all only [lintegral_zero,le_refl,total,law]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
