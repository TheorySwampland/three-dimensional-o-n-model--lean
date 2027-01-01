module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical.Test

/-! The dual contraction preserves countable additivity because
the average at any fixed input graph is finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical

open Network Network.Flow Finset Filter
open Slot (Local Mass point)
open Letter.Period.Magnetic (N normal)
open Letter.Period.Magnetic.Initial (Tested)
open Turn (Same)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u : ℝ}

theorem preserves (μ : Mass F u) : (N.eval _ μ).comp pull ∈ normal (Local F u) := by
  intro t C hC ht hx
  apply μ.property (fun n => pull (t n)) C hC
  · intro n
    exact ((pull.le_of_opNorm_le_of_le pull_bound (ht n))).trans_eq (one_mul C)
  intro w
  have h : Tendsto (fun n => ∑ e : Order w, t n (reorder w e)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using
      (tendsto_finsetSum univ fun e _ => hx (reorder w e))
  simpa only [mul_zero] using! h.const_mul (Fintype.card (Order w):ℝ)⁻¹

def fix : Mass F u →L[ℝ] Mass F u :=
  N.transfer pull preserves

theorem contract : ‖fix (F := F) (u := u)‖ ≤ 1 :=
  (N.norm_transfer_le _ _).trans pull_bound

theorem eval (x : Mass F u) (t : Table.Map (Local F u)) :
    N.eval _ (fix x) t = N.eval _ x (pull t) := rfl

theorem tested {T : Mass F u → ℝ} (hT : Tested T) : Tested (T ∘ fix) := by
  obtain ⟨P,hP⟩ := hT
  exact ⟨pull P,fun x => hP _⟩

theorem points (η : Wide) (w : Local F u) :
    fix (point η w) =
      (Fintype.card (Order w):ℝ)⁻¹ • ∑ e : Order w, point η (reorder w e) := by
  apply N.ext
  intro t
  rw [eval]
  simp only [point,reorder_price,map_smul,map_sum,_root_.smul_apply,_root_.sum_apply,
    N.eval_dirac,smul_eq_mul,← mul_sum]
  change Slot.price F η.val w.val * mean t w = _
  rw [mean,mul_left_comm]

theorem same (η : Wide) (x : Mass F u) : Same η (fix x) x := by
  intro T ht hp
  refine congrFun ((tested ht).ext_point η ht ?_) x
  intro w
  have hc : 0 < (Fintype.card (Order w):ℝ) := by positivity
  rw [Function.comp_apply,points,map_smul,map_sum]
  rw [sum_congr rfl (fun e _ => hp _ _ (reorder_nodes w e)),sum_const,card_univ,
    smul_eq_mul,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical
end
