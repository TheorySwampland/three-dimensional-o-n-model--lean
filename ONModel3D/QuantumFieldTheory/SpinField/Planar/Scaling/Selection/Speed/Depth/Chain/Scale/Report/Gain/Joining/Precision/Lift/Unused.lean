module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Combine
import Mathlib.Logic.Equiv.Prod

/-! If the private transition does not use a distinguished input,
its entire array can be replaced by any other with the same sum.
In particular the centered correction disappears. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Function
open UniqueCFT.Report (Law)
open scoped Classical

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    {X E : ι → Type*} [∀ i, Fintype (X i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ E F) (d : ∀ i, X i → E i)
    (K : (∀ i, X i) → Law Y)

theorem unused (i : ι) (hK : ∀ x y, (∀ j, j ≠ i → x j = y j) → K x = K y)
    (hz : ∑ x, d i x = 0) : combine M d K = 0 := by
  let e := Equiv.piSplitAt i X
  funext y
  rw [combine,push,← Equiv.sum_comp e.symm,Fintype.sum_prod_type,sum_comm,Pi.zero_apply]
  refine sum_eq_zero fun u _ => ?_
  cases isEmpty_or_nonempty (X i) with
  | inl h => exact sum_of_isEmpty _
  | inr h =>
    obtain ⟨a⟩ := h
    let x := e.symm (a,u)
    have ho (b : X i) (j : ι) (hj : j ≠ i) : (e.symm (b,u)) j = x j := by
      simp only [x,e,Equiv.piSplitAt,Equiv.coe_fn_symm_mk,dite_eq_right hj]
    let L := M.toContinuousLinearMap (fun j => d j (x j)) i
    have he (b) : placed M d (e.symm (b,u)) = L (d i b) := by
      unfold placed
      change _ = M (update (fun j => d j (x j)) i (d i b))
      apply congrArg M
      funext j
      by_cases hj : j = i
      · subst j
        have hb : (e.symm (b,u)) i = b := congrArg Prod.fst (e.apply_symm_apply (b,u))
        rw [update_self,hb]
      rw [update_of_ne hj,ho b j hj]
    calc
      _ = ∑ b, (K x).mass y • L (d i b) := by
        refine sum_congr rfl fun b _ => ?_
        rw [he b,hK _ _ (ho b)]
      _ = 0 := by rw [← smul_sum,← map_sum,hz,map_zero,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
