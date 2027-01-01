module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient
import Mathlib.Tactic.Ring

/-! Extract a coefficient at one input of a general graph space. Only the output table varies with the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {W : Type} [MeasurableSpace W]
    {f : ℕ → N W} {T : ℝ → Table.Map W} {w : W} {t p k A B : ℝ}
    {L V : ℝ → ℝ}

theorem row_summable (hb : 0 ≤ B) (h : ∀ j, ‖f j‖ ≤ A * B^(j+1)) :
    ∀ᶠ z : ℝ in 𝓝 0, Summable fun j => z^j • f j := by
  have ht : Tendsto (fun z : ℝ => ‖z‖*B) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using (continuous_norm.tendsto (0:ℝ)).mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with z hz
  have h₀ := (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) hb) hz).mul_left (A*B)
  refine Summable.of_norm_bounded h₀ fun j => ?_
  rw [norm_smul,norm_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left (h j) (pow_nonneg (norm_nonneg z) j)).trans_eq
    (by rw [pow_succ]; ring)

theorem row (hT : AnalyticAt ℝ T t)
    (hs : ∀ᶠ z : ℝ in 𝓝 0, Summable fun j => z^j • f j)
    (hd : ∀ᶠ z : ℝ in 𝓝 0, HasSum (fun j => z^j * N.eval _ (f j) (T (t+z)))
      (deriv (fun s => T s w) (t+z))) (m : ℕ) :
    ∑ j ∈ range (m+1), N.eval _ (f j) (coeff t T (m-j)) =
      ((m+1:ℕ):ℝ) * coeff t T (m+1) w := by
  let K (z : ℝ) := ∑' j, z^j • f j
  have hK : Expands K f := hs.mono fun _ h => h.hasSum
  have hu := (hK.map (N.eval W)).apply (expands hT)
  have hv := measured hT (Table.eval w)
  refine congrFun (hu.unique hv ?_) m
  filter_upwards [hK,hd] with z hz he
  have hk : HasSum (fun j => z^j * N.eval W (f j) (T (t+z))) (N.eval W (K z) (T (t+z))) := by
    simpa only [map_smul,ContinuousLinearMap.apply_apply,_root_.smul_apply,smul_eq_mul] using!
      (ContinuousLinearMap.apply ℝ ℝ (T (t+z))).hasSum ((N.eval W).hasSum hz)
  exact hk.unique he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
