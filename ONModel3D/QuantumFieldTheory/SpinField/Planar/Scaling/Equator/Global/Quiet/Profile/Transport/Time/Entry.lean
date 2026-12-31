module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Time.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Network
import Mathlib.Tactic.Linarith

/-! The physical tensor price controls each entry in the
integer wall unit used in the marked comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Selection.Speed (error)
open Real (exp log)
open Linear (Entries)
open scoped Topology

variable {i : Fin 3} {n : ℕ} {x : Point 2}
variable {ν : Grid.Law} {α κ A β P c C ρ D ξ K ε : ℝ} {k : ℕ} {V : ℝ → Raw}

open Selection.Speed (spacing)

theorem bulk_le (U : Raw) (p : ℝ) : Change.bulk U (terminal p) ≤
    Selection.Observation.Estimate.Ward.price₃ U p := by
  have ht : (terminal p : ℝ) ≤ exp p := Nat.floor_le (Real.exp_pos p).le
  simp only [Selection.Observation.Estimate.Ward.price₃,Change.bulk,tensor,prediction_smul,
    spacing,Real.exp_neg,inv_inv,abs_of_nonneg (pow_nonneg (Real.exp_pos p).le 3),
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => prediction_nonneg ..)

theorem short_entries (hξ : 0 < ξ) (hw : TensorWindow V ξ)
    (hb : ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let n := ⌊u * exp t⌋₊
      Entries n (V t) (Change.bulk (V t) n)) :
    ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s-t| ≤ t^ξ/2 →
      Entries (inner (terminal s)) (V t) B := by
  obtain ⟨B,hB⟩ := hw 1 one_pos
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hb,hB,(tendsto_rpow_atTop hξ).eventually_ge_atTop (2*log 256)]
    with t hb' hc hL s hs
  let p := s-log 256
  have hm : |p-t| ≤ 1*t^ξ := by
    unfold p
    refine abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],?_⟩
    linarith [(abs_le.mp hs).2,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256)]
  have hU := hb' (exp (p-t)) (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hm).1]))
  rw [← Real.exp_add,sub_add_cancel] at hU
  rw [← terminal_inner]
  exact ⟨hU.bounded,hU.support,fun i j =>
    (hU.price i j).trans ((bulk_le _ p).trans ((hc _ hm).trans (le_max_right ..)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
