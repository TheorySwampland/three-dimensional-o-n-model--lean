module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Inverse

/-! After removing the ordinary operator, a moving series of
operators increases order on every input, including terms with
nonzero constant coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : ι → MvPowerSeries ι ℝ} {x y : Series ι E} {n : ℕ}

def higher (F : ι → MvPowerSeries ι ℝ) (A : (ι →₀ ℕ) → Module.End ℝ E) :
    Series ι E →+ Series ι E :=
  (lift A).toAddMonoidHom.comp (change (step F)) - (linear (A 0)).toAddMonoidHom

theorem higher_gain (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (A : (ι →₀ ℕ) → Module.End ℝ E) (h : Same n x y) :
    Same (n+1) (higher F A x) (higher F A y) := by
  have ht (e : ι →₀ ℕ) (he : e.degree ≤ n) :
      term e (change (step F) (x-y)) = term e (x-y) := by
    have ha := change_test hz hd h e (Nat.lt_succ_of_le he)
    rw [map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,← map_sub,← map_sub,← map_sub,
      sub_eq_zero] at ha
    exact ha
  intro d hm
  rw [← sub_eq_zero,← map_sub,← map_sub]
  change term d (lift A (change (step F) (x-y)) - linear (A 0) (x-y)) = 0
  rw [map_sub,term_linear,lift_term,sum_eq_single_of_mem (0,d) (by simp)]
  · rw [ht d (Nat.le_of_lt_succ hm),sub_self]
  rintro ⟨a,b⟩ hab hne
  have hv : a+b = d := mem_antidiagonal.mp hab
  have hh : a ≠ 0 := by
    rintro rfl
    rw [zero_add] at hv
    exact hne (Prod.ext rfl hv)
  have hu := congrArg Finsupp.degree hv
  rw [map_add] at hu
  have h₁ := mt (Finsupp.degree_eq_zero_iff _).mp hh
  change A a (term b (change (step F) (x-y))) = 0
  rw [ht b (by omega),map_sub,h b (by omega),sub_self,map_zero]

theorem higher_initial (hz : ∀ i, constantCoeff (F i) = 0)
    (A : (ι →₀ ℕ) → Module.End ℝ E) (x : Series ι E) :
    term 0 (higher F A x) = 0 := by
  change term 0 (lift A (change (step F) x) - linear (A 0) x) = 0
  rw [map_sub,lift_initial,term_linear,change_initial (step_zero hz),sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
