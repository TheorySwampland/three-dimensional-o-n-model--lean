module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Head
import Mathlib.Tactic.NormNum

/-! Pass to the origin for inputs varying along an arbitrary real filter with a common geometric bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

theorem gathered_limit (D : Record F W η θ B X) {C : ℝ} {l : Filter ℝ}
    {u : ℝ → ℕ → N W} {y : N W}
    (hl : l ≤ 𝓝 0) (hC : 1 ≤ C)
    (hx : ∀ᶠ t in l, ∀ n, ‖u t n‖ ≤ C^(X.card+n))
    (hy : Tendsto (fun t => u t 0) l (𝓝 y)) :
    Tendsto (fun t => D.gathered (u t) t) l (𝓝 (D.lower D.room.le y)) := by
  let A := D.majorant C
  have ht : Tendsto (fun t : ℝ => A * |t|) l (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using ((continuous_abs.tendsto (0:ℝ)).const_mul A).mono_left hl
  have hz : Tendsto (fun t => A^X.card * (A * |t|) * 2) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (ht.const_mul (A^X.card)).mul_const 2
  have h : Tendsto (fun t => D.gathered (u t) t - D.lower D.room.le (u t 0)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [hx,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with t h₀ h₁
    exact gathered_tail D hC h₀ h₁
  have h' : Tendsto (fun t => D.lower D.room.le (u t 0)) l (𝓝 (D.lower D.room.le y)) :=
    ((D.lower D.room.le).continuous.tendsto y).comp hy
  simpa only [sub_add_cancel,zero_add] using h.add h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
