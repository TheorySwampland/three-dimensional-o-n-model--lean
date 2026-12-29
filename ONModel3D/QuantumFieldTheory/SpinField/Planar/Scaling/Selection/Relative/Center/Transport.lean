module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Transfer

/-! The equation on signed laws moves the law forward in coordinates
and acts by the transpose posterior. Read on a variable test, it is
the reverse identity with the opposite change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries Module Finset

variable {ι : Type} [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b F : ι → MvPowerSeries ι ℝ} {A : (ι →₀ ℕ) → Module.End ℝ E}
    {Q : Series ι (Dual ℝ E)}

def reading (Q : Series ι (Dual ℝ E)) := value (fun d => term d Q)

theorem reading_embed (Q : Series ι (Dual ℝ E)) (x : E) :
    reading Q (embed x) = evaluate (Dual.eval ℝ E x) Q := by
  ext d
  exact value_embed (fun d => term d Q) x d

theorem adjoint (A : (ι →₀ ℕ) → Module.End ℝ E)
    (Q : Series ι (Dual ℝ E)) (x : E) :
    reading (lift (fun d => Dual.transpose (A d)) Q) (embed x) =
      reading Q (lift A (embed x)) := by
  ext d
  rw [reading_embed,evaluate_coeff,lift_term,reading,value_coeff,map_sum]
  simp only [lift_embed,Dual.transpose_apply,LinearMap.comp_apply,Dual.eval_apply]
  exact Finsupp.sum_antidiagonal_swap d (fun i j => term j Q (A i x))

variable [Fintype ι]

def propagate (F : ι → MvPowerSeries ι ℝ) (A : (ι →₀ ℕ) → Module.End ℝ E)
    (Q : Series ι (Dual ℝ E)) :=
  lift (fun d => Dual.transpose (A d)) (change (step F) Q)

theorem transport_read (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst a (b i) = X i)
    (Q : Series ι (Dual ℝ E)) (x : Series ι E) :
    reading (change a Q) x = subst a (reading Q (change b x)) := by
  refine transfer ha hb hab (fun y => ?_) x
  rw [reading_embed,reading_embed,evaluate_change ha]

theorem transported (ha : ∀ i, constantCoeff (step F i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst (step F) (b i) = X i)
    (he : propagate F A Q = Q) (x : E) :
    reading Q (embed x) = subst (step F) (reading Q (backward b A (embed x))) := by
  conv_lhs => rw [← he,propagate,adjoint A]
  exact transport_read ha hb hab _ _

theorem propagate_one {e : E} (ha : ∀ i, constantCoeff (step F i) = 0)
    (h₀ : A 0 e = e) (h₁ : ∀ d, d ≠ 0 → A d e = 0)
    (hq : reading Q (embed e) = 1) :
    reading (propagate F A Q) (embed e) = 1 := by
  have ht : lift A (embed e) = embed e := by
    apply Series.ext
    intro d
    rw [lift_embed,term_embed]
    split
    · subst d
      exact h₀
    exact h₁ _ ‹_›
  rw [propagate,adjoint,ht,reading_embed,evaluate_change ha,← reading_embed,hq]
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero ha),map_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
