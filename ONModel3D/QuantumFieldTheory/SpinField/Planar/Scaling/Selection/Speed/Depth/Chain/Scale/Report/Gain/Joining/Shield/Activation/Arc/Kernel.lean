module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient
import Mathlib.Tactic.Ring

/-! Sum one registered insertion against an arbitrary moving output table. Its cost gives a radius independent of the input state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {B t : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {T : Wide → ℝ → Table.Map W}

def kernel (D : Record F W η θ B X) (a : Wide) (w : W) (z : ℝ) : N W :=
  ∑' i, z^i • D.run a i w

theorem kernel_expands (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (w : W) :
    Expands (kernel D a w) (fun i => D.run a i w) := by
  have ht : Tendsto (fun z : ℝ => ‖z‖*B) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using (continuous_norm.tendsto (0:ℝ)).mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with z hz
  have hB := zero_le_one.trans D.one
  have h := (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) hB) hz).mul_left
    (((X.card:ℝ)+Slot.size F (D.graph w))*B)
  refine (Summable.of_norm_bounded h fun i => ?_).hasSum
  rw [norm_smul,norm_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left (D.cost a ha hb i w) (pow_nonneg (norm_nonneg z) i)).trans_eq
    (by rw [pow_succ]; ring)

theorem kernel_value (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (w : W) :
    ∀ᶠ z : ℝ in 𝓝 0, ∀ f : Table.Map W,
      HasSum (fun i => z^i * N.eval _ (D.run a i w) f) (N.eval _ (kernel D a w z) f) := by
  filter_upwards [kernel_expands (D := D) ha hb w] with z hz f
  simpa only [map_smul,ContinuousLinearMap.apply_apply,_root_.smul_apply,smul_eq_mul] using!
    (ContinuousLinearMap.apply ℝ ℝ f).hasSum ((N.eval W).hasSum hz)

theorem moving (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (hT : AnalyticAt ℝ (T a) t) (w : W) :
    Expands (fun z => N.eval _ (kernel D a w z) (T a (t+z)))
      (fun m => ∑ i ∈ range (m+1), N.eval _ (D.run a i w) (coeff t (T a) (m-i))) :=
  ((kernel_expands ha hb w).map (N.eval W)).apply (expands hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
