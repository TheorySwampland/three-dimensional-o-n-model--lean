module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Restricted

/-! Apply arbitrary coefficients to the retained letters and
allow the full word to be numbered in another order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Function
open Joining.Seed.Extract (fixed fixed_eq)
open scoped Classical

variable {I J L A E G : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : ContinuousMultilinearMap ℝ (fun _ : I => E) G) (U : A → E) (e : J ↪ I)
    {v : E} (h : ∑ a, U a = v)

include h

theorem selected (f : (J → A) → ℝ) :
    ∑ y : I → A, f (y ∘ e) • P (U ∘ y) =
      ∑ x : J → A, f x • P (extend e (U ∘ x) (fun _ => v)) := by
  simp_rw [← restricted P U e h,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp [smul_ite]

variable [Fintype L] [DecidableEq L]

theorem renumber (d : I ≃ L) (g : J ↪ L) (f : (J → A) → ℝ) :
    ∑ w : L → A, f (w ∘ g) • P (fun i => U (w (d i))) =
      ∑ x : J → A, f x • P (extend (g.trans d.symm.toEmbedding) (U ∘ x) (fun _ => v)) := by
  rw [← selected P U (g.trans d.symm.toEmbedding) h]
  refine Fintype.sum_equiv (Equiv.arrowCongr d.symm (Equiv.refl A)) _ _ fun w => ?_
  have he : (Equiv.arrowCongr d.symm (Equiv.refl A) w) ∘
      (g.trans d.symm.toEmbedding) = w ∘ g := by
    ext i
    change w (d (d.symm (g i))) = _
    rw [d.apply_symm_apply]
    rfl
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
