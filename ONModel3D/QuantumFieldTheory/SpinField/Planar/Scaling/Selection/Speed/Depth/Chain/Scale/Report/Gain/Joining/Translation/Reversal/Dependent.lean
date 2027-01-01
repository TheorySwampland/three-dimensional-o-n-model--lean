module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Multilinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend one graph slot at a time while retaining the individual support space at each input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Acceleration.Scalar

variable {n : ℕ} {E : Fin n → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 850000 in
theorem complexify (f : ContinuousMultilinearMap ℝ E G) :
    ∃ g : ContinuousMultilinearMap ℂ (fun i => Hull (E i)) G,
      ‖g‖ ≤ 2^n * ‖f‖ ∧ ∀ x : ∀ i, E i, g (fun i => embed (E i) (x i)) = f x := by
  induction n generalizing G with
  | zero =>
    refine ⟨ContinuousMultilinearMap.constOfIsEmpty ℂ _ (f 0),?_,?_⟩
    · rw [ContinuousMultilinearMap.norm_constOfIsEmpty,pow_zero,one_mul]
      simpa using f.le_opNorm 0
    exact fun x => congrArg f (Subsingleton.elim 0 x)
  | succ n ih =>
    let A := lifted (E := E (Fin.last n)) (G := G)
    let B := continuousMultilinearCurryRightEquiv ℝ E G f
    let L := continuousMultilinearCurryRightEquiv ℂ (fun i => Hull (E i)) G
    obtain ⟨g,hg,he⟩ := ih (A.compContinuousMultilinearMap B)
    refine ⟨L.symm g,?_,?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      have hh : ‖A.compContinuousMultilinearMap B‖ ≤ 2 * ‖f‖ := by
        refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
        have hb : ‖B‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
        rw [hb]
        exact mul_le_mul_of_nonneg_right lifted_norm (norm_nonneg _)
      exact hg.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))
    intro x
    change g (fun i => embed (E i.castSucc) (Fin.init x i))
      (embed (E (Fin.last n)) (x (Fin.last n))) = f x
    rw [he (Fin.init x)]
    change line (B (Fin.init x)) (embed _ (x (Fin.last n))) = f x
    rw [line_embed]
    change f (Fin.snoc (Fin.init x) (x (Fin.last n))) = f x
    rw [Fin.snoc_init_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
