module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Real
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! At every moving base, a finite linear combination of measured
entries can be taken before or after the diagonal derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Selection.Path Finset

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {I : Type} [Fintype I]

theorem regular (p : FormalMultilinearSeries ℝ X Y) (n i : ℕ) :
    ContDiff ℝ i (p.partialSum n) := by
  refine ContDiff.sum (s := range n) (f := fun j x => p j (fun _ => x)) fun j _ => ?_
  exact (p j).contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)

theorem weighted (p : FormalMultilinearSeries ℝ X Y) (w : I → ℝ) (f : I → Y → ℝ)
    (hf : ∀ j, AnalyticAt ℝ (f j) (origin p)) (n i : ℕ) (x : X) :
    jetValue ((fun y => ∑ j, f j y * w j) ∘ p.partialSum (n+1)) i x =
      ∑ j, jetValue (f j ∘ p.partialSum (n+1)) i x * w j := by
  let F (j : I) := f j ∘ p.partialSum (n+1)
  have hF (j : I) : ContDiffAt ℝ i (F j) 0 := by
    refine ContDiffAt.comp 0 ?_ (regular p (n+1) i).contDiffAt
    rw [partialSum_zero]
    exact (hf j).contDiffAt
  have he : (fun y => ∑ j, f j y * w j) ∘ p.partialSum (n+1) =
      fun z => ∑ j, w j • F j z :=
    funext fun z => sum_congr rfl fun j _ => mul_comm _ _
  rw [he,jetValue,iteratedFDeriv_fun_sum_apply (f := fun j z => w j • F j z)
    (fun j _ => (hF j).const_smul (w j)),_root_.sum_apply,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (hF j),_root_.smul_apply,jetValue]
  simp only [F,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
