module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Use a genuine subwindow for prescribed radii, and a fixed logarithmic depth for distant positions. Both leave room for every fixed spatial multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request

open Filter Asymptotics TreeJet
open Meet (depth window PositiveScale)
open scoped Topology

variable {l : Filter ℕ} {T T₀ : ℕ → ℕ} {C D : ℕ} {w : ℕ → ℝ}

theorem narrow (hsmall : (fun s => (T₀ s:ℝ)) =o[l] fun s => (T s:ℝ))
    (hle : ∀ᶠ s in l, T₀ s ≤ T s) (hc : 1 ≤ C) :
    Tendsto id (late l T₀) (late l T) ∧ (∀ᶠ z in late l T₀, C*z.2 ≤ T z.1) := by
  refine ⟨tendsto_inf.mpr ⟨late_stage.prodMk late_high,tendsto_principal.mpr ?_⟩,?_⟩
  · filter_upwards [late_stage.eventually hle,Lag.Panel.late_bound] with z h hz
    exact hz.trans h
  have hp := ratio_pos hc
  filter_upwards [late_stage.eventually (hsmall.bound (inv_pos.mpr hp)),Lag.Panel.late_bound]
    with z h hz
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _),
    le_inv_mul_iff₀ hp] at h
  exact (Nat.mul_le_mul_left _ hz).trans (by exact_mod_cast h)

theorem visiting (hw : PositiveScale l w) (hr : ∀ D, ∀ᶠ s in l, depth w D s ≤ T s)
    (hD : 1 ≤ D) (C : ℕ) :
    Tendsto (fun s => (s,depth w D s)) l (late l T) ∧
      (∀ᶠ s in l, C*depth w D s ≤ T s) := by
  refine ⟨tendsto_inf.mpr ⟨tendsto_id.prodMk (Whitney.Read.depth_top hw hD),
    tendsto_principal.mpr (hr D)⟩,?_⟩
  filter_upwards [hw.upper_depth D,hr (C*(D+1))] with s hs ht
  refine le_trans ?_ ht
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Meet.lower_depth ..)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request
end
