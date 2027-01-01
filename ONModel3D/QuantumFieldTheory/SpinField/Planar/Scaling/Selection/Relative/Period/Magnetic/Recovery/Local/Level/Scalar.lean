module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior


/-! Linear rules for the low jet pairing and multilinear expansion on finite real input measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)


theorem pair_sum {ι : Type} (T : Values n (X →L[ℝ] ℝ)) (s : Finset ι) (v : ι → Values n X) :
    pair T (∑ i ∈ s, v i) = ∑ i ∈ s, pair T (v i) := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_)
  rw [map_sub,sub_eq_zero,← probe_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => probe_apply _ _ _

theorem pair_smul (T : Values n (X →L[ℝ] ℝ)) (c : ℝ) (v : Values n X) :
    pair T (c • v) = c • pair T v := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_)
  rw [map_sub,sub_eq_zero,← probe_apply,map_smul,map_smul,probe_apply]

theorem product_sum {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    (V : (i : Fin k) → ι i → Values n X) :
    multiply n f (fun i => ∑ j, V i j) =
      ∑ t : ∀ i, ι i, multiply n f (fun i => V i (t i)) := by
  funext l
  simp only [multiply,Finset.sum_apply,ContinuousMultilinearMap.map_sum,Finset.smul_sum]
  rw [sum_comm]

theorem product_smul (c : Fin k → ℝ) (V : Fin k → Values n X) :
    multiply n f (fun i => c i • V i) = (∏ i, c i) • multiply n f V := by
  funext l
  simp only [multiply,Pi.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [f.map_smul_univ c (fun i => V i (σ i)),smul_comm]

theorem product_swap (v w : Fin k → Values n X) (i : Fin k)
    (x y : Values n X) (he : ∀ j, j ≠ i → v j = w j) (hw : w i = y) :
    multiply n f (Function.update v i (x+y)) =
      multiply n f (Function.update v i x) + multiply n f w := by
  have hg (σ : Fin k → Index n) (t : Values n X) :
      (fun j => Function.update v i t j (σ j)) =
        Function.update (fun j => v j (σ j)) i (t (σ i)) := by
    funext j
    by_cases h : j = i <;> simp [h]
  have hu : w = Function.update v i y := by
    funext j
    by_cases h : j = i
    · rw [h,hw,Function.update_self]
    rw [Function.update_of_ne h,he _ h]
  rw [hu]
  funext l
  simp only [multiply,Pi.add_apply,hg,ContinuousMultilinearMap.map_update_add,smul_add,
    Finset.sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
