module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count.Weight
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! The packet estimate and the attachment estimate accept
all sufficiently large choices of the same support weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Finset
open Acceleration.Register (Cluster Packet size output title constant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n d : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset (Finset (Finset Site))}

open Filter Real
open Acceleration.Cluster (Budget prices)

theorem mesh_weight (H : ℝ) :
    ∀ᶠ q : ℝ in atTop, Count.constant H * exp (2-log (q^2)) ≤ 1/2 := by
  have he := (tendsto_const_nhds (x := Count.constant H * exp 2)).div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ)))
  filter_upwards [eventually_gt_atTop 0,he.eventually_le_const
    (by norm_num : (0:ℝ) < 1/2)] with q hq hh
  rw [exp_sub,exp_log (by positivity),← mul_div_assoc]
  exact hh

theorem threshold (m : ℕ) (H : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ q : ℝ in atTop, Budget (constant m H) C ε q ∧
      Count.constant H * exp (2-log (q^2)) ≤ 1/2 :=
  (prices (Acceleration.Register.constant_one m H) hC hε).and (mesh_weight H)

theorem exponential {A E : Type} [Fintype A] [NormedAddCommGroup E]
    (hq : 0 < q) (Y : Finset Site) (a : A → E) :
    Activity.size a * exp (log (q^2)*(Y.card-1:ℕ)) = weighted q Y a := by
  rw [exp_mul_natCast,exp_log (by positivity),weighted,mul_comm]

theorem small_rate (hq : 1 ≤ q) : 0 < (q^6)⁻¹ := by
  have := one_pos.trans_le hq
  positivity

theorem small_cost (hq : 1 ≤ q) (ht : t ≤ (q^6)⁻¹) : q^6*t ≤ 1 :=
  (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
    (mul_inv_cancel₀ (pow_ne_zero _ (one_pos.trans_le hq).ne'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
