module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Jet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Operator.Result
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Compact operator families define responses on the unit cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open QFTInfra.Foundation (Point)
open Set Metric
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : Point 2 → X →L[ℝ] ℝ} {x : Point 2}

theorem jet_response (h : ContDiff ℝ ∞ R) (hs : ∀ x, 1 < ‖x‖ → R x = 0) :
    Axis.Operator.Response (jet R) := by
  have hs' : tsupport R ⊆ closedBall 0 1 :=
    closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr
      (le_of_not_gt fun hv => hx (hs _ hv))) isClosed_closedBall
  have hc : HasCompactSupport R :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs'
  refine ⟨?_,?_,?_,jet_derivative h⟩
  · intro n x hx
    have hz : iteratedFDeriv ℝ n.val R x = 0 := by
      by_contra hn
      exact hx.not_ge (mem_closedBall_zero_iff.mp
        (hs' (support_iteratedFDeriv_subset n.val hn)))
    rw [jet,hz]
    rfl
  · intro n g
    have ht : Continuous (jet R n) :=
      (h.continuous_iteratedFDeriv (m := n.val) (by simp)).eval continuous_const
    exact ht.clm_apply continuous_const
  obtain ⟨C,_,hC⟩ := hc.exists_bound_iteratedFDeriv h 6
  refine ⟨C,fun n x => ?_⟩
  exact ((iteratedFDeriv ℝ n.val R x).le_opNorm (directions n.val)).trans
    (by simpa only [directions_one,Finset.prod_const_one,mul_one] using
      hC n.val (by omega) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
