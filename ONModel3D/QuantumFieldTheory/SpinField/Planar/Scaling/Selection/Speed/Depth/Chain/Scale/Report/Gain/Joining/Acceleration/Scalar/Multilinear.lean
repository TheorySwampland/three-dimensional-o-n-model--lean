module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Extend
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend a multilinear map one argument at a time. Each
step consumes only a factor of two in the norm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

theorem multilinear (n : ℕ) (f : E [×n]→L[ℝ] G) :
    ∃ g : Hull E [×n]→L[ℂ] G, ‖g‖ ≤ 2^n * ‖f‖ ∧
      ∀ x : Fin n → E, g (fun i => embed E (x i)) = f x := by
  induction n generalizing G with
  | zero =>
    let y := continuousMultilinearCurryFin0 ℝ E G f
    refine ⟨(continuousMultilinearCurryFin0 ℂ (Hull E) G).symm y,?_,?_⟩
    · rw [LinearIsometryEquiv.norm_map,pow_zero,one_mul]
      exact (LinearIsometryEquiv.norm_map _ _).le
    intro x
    rw [continuousMultilinearCurryFin0_symm_apply_apply]
    exact congrArg f (Subsingleton.elim (0:Fin 0 → E) x)
  | succ n ih =>
    let A := lifted (E := E) (G := G)
    let B := continuousMultilinearCurryRightEquiv' ℝ n E G f
    let L := continuousMultilinearCurryRightEquiv' ℂ n (Hull E) G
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
    change g (fun i => embed E (Fin.init x i)) (embed E (x (Fin.last n))) = f x
    rw [he (Fin.init x)]
    change line (B (Fin.init x)) (embed E (x (Fin.last n))) = f x
    rw [line_embed]
    change f (Fin.snoc (Fin.init x) (x (Fin.last n))) = f x
    rw [Fin.snoc_init_self]

theorem term (n : ℕ) (p : E [×n]→L[ℝ] F) :
    ∃ q : Hull E [×n]→L[ℂ] Hull F, ‖q‖ ≤ 2^n * ‖p‖ ∧
      ∀ x, q (fun _ => embed E x) = embed F (p (fun _ => x)) := by
  obtain ⟨q,hq,he⟩ := multilinear n ((embed F).compContinuousMultilinearMap p)
  refine ⟨q,hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),fun x => he (fun _ => x)⟩
  have hh : ‖embed F‖ ≤ 1 := (embed F).opNorm_le_bound zero_le_one fun x =>
    by rw [embed_norm,one_mul]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hh)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
