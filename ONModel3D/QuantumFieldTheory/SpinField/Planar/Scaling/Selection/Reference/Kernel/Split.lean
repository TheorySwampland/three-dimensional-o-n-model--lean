module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Product

/-! Separate the measured base, the first variation and the higher posterior update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Finset Meet Meet.Posterior
open Path.Series (trim trim_eq trim_series composition_eq)
open scoped Topology

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : FormalMultilinearSeries ℝ E E} {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {u : F} {N : ℕ}

open FormalMultilinearSeries

theorem sum_comp (a b : FormalMultilinearSeries ℝ E F) (p : FormalMultilinearSeries ℝ X E) :
    (a+b).comp p = a.comp p + b.comp p := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [FormalMultilinearSeries.add_apply,_root_.add_apply,FormalMultilinearSeries.comp,
    _root_.sum_apply,compAlongComposition_apply,sum_add_distrib]

theorem const_comp (u : F) (p : FormalMultilinearSeries ℝ X E) :
    (constFormalMultilinearSeries ℝ E u).comp p = constFormalMultilinearSeries ℝ X u := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  cases k with
  | zero =>
    rw [comp_coeff_zero']
    rfl
  | succ k =>
    rw [constFormalMultilinearSeries_apply_succ,FormalMultilinearSeries.comp,
      _root_.sum_apply,_root_.zero_apply]
    refine sum_eq_zero fun c _ => ?_
    rw [compAlongComposition_apply,
      constFormalMultilinearSeries_apply_of_ne_zero (c.length_pos_of_pos (Nat.succ_pos k)).ne']
    rfl

def firstOrder (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) (u : F) :
    Layers E F →L[ℝ] F :=
  (feedback L u).comp (potential E F) +
    (baseline L).comp ((ContinuousLinearMap.snd ℝ E F).comp
      (ContinuousLinearMap.snd ℝ (E × F) (E × F)))

/-- At orders two and above the posterior component of the row
is already the full product. Lower orders come from the base equation
and the two linear maps on the signed functional. -/
theorem split (T : FormalMultilinearSeries ℝ E E) (h : baseline L u = u) :
    product L u = constFormalMultilinearSeries ℝ (Layers E F) u +
      (firstOrder L u).compFormalMultilinearSeries
        (FormalMultilinearSeries.id ℝ (Layers E F) 0) +
      (ContinuousLinearMap.snd ℝ E F).compFormalMultilinearSeries (update T L u) := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  match k with
  | 0 =>
    simp only [product,FormalMultilinearSeries.add_apply,_root_.add_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',mixed,
      id_apply_zero,map_zero,update,_root_.zero_apply,add_zero]
    change L 0 (potential E F ∘ v) u = u
    rw [show potential E F ∘ v = 0 from Subsingleton.elim _ _]
    exact h
  | 1 =>
    have hv : v = fun _ => v 0 := funext fun j => congrArg v (Subsingleton.elim _ _)
    rw [hv]
    simp only [product,FormalMultilinearSeries.add_apply,_root_.add_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',mixed,cross_diag,
      constFormalMultilinearSeries_apply_succ,id_apply_one,update,
      _root_.zero_apply,map_zero,zero_add,add_zero]
    change _ + L 0 (fun _ => (v 0).1.1) (v 0).2.2 = _
    rw [show (fun _ : Fin 0 => (v 0).1.1) = 0 from Subsingleton.elim _ _]
    rfl
  | k+2 =>
    simp only [product,FormalMultilinearSeries.add_apply,_root_.add_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',mixed,
      constFormalMultilinearSeries_apply_succ,id_apply_of_one_lt ℝ (Layers E F) 0
        (show 1 < k+2 by omega),_root_.zero_apply,map_zero,zero_add]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
