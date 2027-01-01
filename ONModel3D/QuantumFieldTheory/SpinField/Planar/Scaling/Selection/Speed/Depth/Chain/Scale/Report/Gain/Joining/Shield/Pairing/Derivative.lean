module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Cancellation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the forward Taylor coefficients by differentiating the
test and its graph together. The submodule at the end has only one
additional active position per derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open Acceleration.Start
open Acceleration.Start.Operation

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n l k : ℕ} {D : Operation G} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {cut : ℕ → Submodule ℝ G} {B C : ℝ}

theorem derivative (h : D.Paired k T) (P : V [×l]→L[ℝ] G) (v : Fin l → V) :
    T k 0 (D.jet P k 0 v) = (k.factorial:ℝ) * T 0 k (P v) := by
  let f := fun j m => D.jet P j m v
  have hf := h.factorial f (fun j _ m => D.jet_successor P j m v) le_rfl 0
  have ho : readJet T f 0 k = T 0 k (P v) := by
    rw [readJet,Finset.sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos k))]
    · rw [Nat.sub_zero]
      exact congrArg (T 0 k) (congrArg (fun Q : V [×l]→L[ℝ] G => Q v) (D.jet_origin P))
    intro i _ hi
    simp only [f,Operation.jet,ite_eq_right hi,_root_.zero_apply,map_zero]
  rw [Nat.zero_add,ho,Nat.factorial_zero,Nat.cast_one,one_mul] at hf
  simpa only [readJet,Nat.zero_add,sum_range_one,Nat.sub_zero,f] using hf

theorem derivative_bound (h : D.Paired k T) (he : D.Expense (n+k) C) (hl : D.Local cut)
    (P : V [×l]→L[ℝ] G) (v : Fin l → V) (hp : P v ∈ cut l)
    (hb : 0 ≤ B) (ht : ∀ x ∈ cut (l+k), |T k 0 x| ≤ B * ‖x‖) :
    |T 0 k (P v)| ≤ B * (‖P‖ * ∏ i, ‖v i‖) * coefficient (4*C) n k := by
  have hj := jet_bound (k := k) (m := 0) he P (by omega)
  rw [pow_zero,mul_one,Nat.cast_add] at hj
  have hr := ht _ (D.jet_mem hl P k 0 v hp)
  rw [derivative h,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hr
  rw [coefficient,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact hr.trans ((mul_le_mul_of_nonneg_left (((D.jet P k 0).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hj (prod_nonneg fun _ _ => norm_nonneg _))) hb).trans_eq
      (by ring))

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
