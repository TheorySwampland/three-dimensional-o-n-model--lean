module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Mark

/-! Both columns of the return kernel and the mixed readings are elementary combinations of marked matrix entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

namespace Mark

variable {E K U X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℝ}
    (a : Mark E K) (b : U →L[ℝ] E)

theorem columns (L : E →L[ℝ] X) (n : ℕ) :
    L.comp ((a.rest^n).comp ((a.T.comp a.f).coprod (-b))) =
      block (a.entries b L) (L.comp b) (a.g.comp b) n := by
  apply ContinuousLinearMap.ext
  intro z
  change L ((a.rest^n) (a.T (a.f z.1) + -(b z.2))) = _
  rw [map_add,map_neg,map_add,map_neg]
  change L (a.chain n (a.f z.1)) + -L ((a.rest^n) (b z.2)) = _
  cases n with
  | zero =>
    rw [block_zero,entries_left,pow_zero,sub_eq_add_neg]
    rfl
  | succ n =>
    rw [block_succ,entries_left,ContinuousLinearMap.comp_apply,entries_right]

theorem kernel (c : E →L[ℝ] U) :
    (a.feedback b c).kernel = block (a.entries b (a.g.prod c)) ((a.g.prod c).comp b)
      (a.g.comp b) := funext (a.columns b _)

theorem rest_column (L : E →L[ℝ] X) (x : E) :
    (fun n : ℕ => L ((a.rest^n) x)) =
      delay (L x) (fun n => L (a.chain n x) - a.entries b L n (a.g x,0)) := by
  funext n
  cases n with
  | zero => rw [delay,pow_zero]; rfl
  | succ n => rw [delay,entries_left,rest_succ,map_sub]

theorem decay_column (hr : 0 < r) (L : E →L[ℝ] X) (x : E)
    (ha : Decay r (a.entries b L)) (hx : Decay r fun n => L (a.chain n x)) :
    Decay r fun n : ℕ => L ((a.rest^n) x) := by
  rw [a.rest_column b L x]
  exact (hx.sub (ha.apply (a.g x,0))).delay hr _

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
