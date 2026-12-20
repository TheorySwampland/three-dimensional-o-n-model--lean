module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Batch

/-! Products of two ordered coordinate monomials determine a continuous
linear functional on two layers. Use the existing dot-kernel density
lemma on both coordinate families at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Q n l : ℕ}

def layerCoord (a : Bool × Coord N Q) : C(DoublePatch N Q,ℝ) :=
  if a.1 then (coord a.2).comp ContinuousMap.fst else (coord a.2).comp ContinuousMap.snd

theorem layerCoord_separates (x y : DoublePatch N Q) (h : x ≠ y) :
    ∃ a, layerCoord a x ≠ layerCoord a y := by
  by_cases he : x.1 = y.1
  · obtain ⟨i,hi⟩ := coord_separates x.2 y.2 fun hf => h (Prod.ext he hf)
    exact ⟨(false,i),hi⟩
  · obtain ⟨i,hi⟩ := coord_separates x.1 y.1 he
    exact ⟨(true,i),hi⟩

def layerProduct (p : Fin n → Coord N Q) (q : Fin l → Coord N Q) : C(DoublePatch N Q,ℝ) :=
  (monomial coord p).comp ContinuousMap.fst * (monomial coord q).comp ContinuousMap.snd

theorem layerProduct_apply (p : Fin n → Coord N Q) (q : Fin l → Coord N Q)
    (x : DoublePatch N Q) :
    layerProduct p q x = (∏ j, coord (p j) x.1) * ∏ j, coord (q j) x.2 := by
  simp only [layerProduct,ContinuousMap.mul_apply,ContinuousMap.comp_apply,
    ContinuousMap.fst_apply,ContinuousMap.snd_apply,monomial,ContinuousMap.prod_apply]

theorem layerProduct_cons_left (a : Coord N Q) (p : Fin n → Coord N Q)
    (q : Fin l → Coord N Q) :
    layerCoord (true,a) * layerProduct p q = layerProduct (Fin.cons a p) q := by
  ext x
  rw [ContinuousMap.mul_apply,layerProduct_apply,layerProduct_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]
  rfl

theorem layerProduct_cons_right (a : Coord N Q) (p : Fin n → Coord N Q)
    (q : Fin l → Coord N Q) :
    layerCoord (false,a) * layerProduct p q = layerProduct p (Fin.cons a q) := by
  ext x
  rw [ContinuousMap.mul_apply,layerProduct_apply,layerProduct_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact mul_left_comm _ _ _

theorem ext_of_layerProduct {L : C(DoublePatch N Q,ℝ) →L[ℝ] ℝ}
    (h : ∀ (n l : ℕ) (p : Fin n → Coord N Q) (q : Fin l → Coord N Q),
      L (layerProduct p q) = 0) : L = 0 := by
  refine DotKernel.AnnihilatesPowers.eq_zero ?_ layerCoord_separates
  intro m
  induction m generalizing L with
  | zero =>
    have he : layerProduct (N := N) (Q := Q) Fin.elim0 Fin.elim0 = 1 := by
      ext x
      simp [layerProduct_apply]
    rw [pow_zero,DotKernel.both_one,← he,h]
    norm_num
  | succ m ih =>
    rw [DotKernel.both_pow_succ]
    apply Finset.sum_eq_zero
    rintro ⟨b,a⟩ _
    apply ih
    intro n l p q
    rw [DotKernel.weighted_apply]
    cases b
    · rw [layerProduct_cons_right,h]
    · rw [layerProduct_cons_left,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
