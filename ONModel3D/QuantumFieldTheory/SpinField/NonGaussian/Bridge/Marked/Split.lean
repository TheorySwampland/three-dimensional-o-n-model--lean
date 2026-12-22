module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Time

/-! Concatenation with a terminal reading. At a first arrival the
continuation reads the remaining radii, before the stay at that site
has been integrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open MeasureTheory Filter
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    {q : I → ℝ} {f : (I → ℝ) → ℝ≥0∞}

private theorem cancel (b j : I) (v : List I) (h : History I) :
    read g (h 0) j b f (j :: v) * ENNReal.ofReal (vacuum g (h 0)) =
      if finish j v = b then run g j v (endCost g b f) h else 0 := by
  rw [read]
  by_cases hv : finish j v = b
  · rw [ite_eq_left ⟨rfl,hv⟩,ite_eq_left hv,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (vacuum_pos _ _)).ne'
        ENNReal.ofReal_ne_top]
    exact run_present g j v (endCost_present g b f) _ _ rfl
  · simp [hv]

theorem split_at (q : I → ℝ) (a b : I) (f : (I → ℝ) → ℝ≥0∞)
    (u : List I) (j : I) (v : List I) :
    read g q a b f (u ++ j :: v) =
      arrival g q a j u (fun h => read g (h 0) j b f (j :: v)) := by
  unfold arrival
  simp only [cancel]
  cases u with
  | nil =>
    by_cases hj : j = a
    · subst a
      simp only [List.nil_append,List.head?_cons,List.tail_cons,ite_true,run_nil,read,true_and]
      split <;> simp_all
    · simp [read,hj]
  | cons i u =>
    by_cases hi : i = a
    · subst i
      have he : finish a (u ++ [j]) = j := by rw [finish_append]; rfl
      simp only [List.cons_append,List.head?_cons,List.tail_cons,read,ite_true,true_and,
        show u ++ j :: v = (u ++ [j]) ++ v by simp,run_append g a (u ++ [j]) v,
        finish_append a (u ++ [j]),he]
      by_cases hv : finish j v = b <;> simp [hv]
    · simp [read,hi]

def total (q : I → ℝ) (a b : I) (f : (I → ℝ) → ℝ≥0∞) :=
  ∑' w, read g q a b f w

theorem total_cons (q : I → ℝ) (a b : I) (f : (I → ℝ) → ℝ≥0∞) :
    total g q a b f = ∑' w, read g q a b f (a :: w) := by
  rw [total,tsum_list,read,zero_add,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  intro i _ hi
  simp [read,hi]

theorem total_measurable (a b : I) (hf : Measurable f) :
    Measurable fun t : History I => total g (t 0) a b f :=
  Measurable.tsum fun w => (measurable_read g a b hf w).comp
    (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)

theorem suffix (q : I → ℝ) (a b : I) (hf : Measurable f) (u : List I) (j : I) :
    (∑' v, read g q a b f (u ++ j :: v)) =
      arrival g q a j u (fun h => total g (h 0) j b f) := by
  have hm (v) : Measurable (fun h : History I => read g (h 0) j b f (j::v)) :=
    (measurable_read g j b hf (j::v)).comp
      (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  simp_rw [split_at,total_cons,arrival_tsum g q a j u hm]

theorem total_one (hq : 0 ≤ q) (a b : I) :
    total g q a b 1 = ENNReal.ofReal (response g q a b) := by
  simp only [total,read_one,ordinary_total g hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
