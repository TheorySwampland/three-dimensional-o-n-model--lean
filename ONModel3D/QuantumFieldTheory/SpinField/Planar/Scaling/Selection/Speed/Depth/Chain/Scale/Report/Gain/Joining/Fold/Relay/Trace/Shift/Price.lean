module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Late

/-! Bound one forward displacement in the same two-sided growth estimate as the inward observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

open Finset Filter Meet Module TreeJet
open Meet.Trajectory (layer)
open Meet.Resolvent (Sequence)
open Real (exp)
open Lag.Panel (pullPrice price_mild)
open scoped Topology

variable {l : Filter ℕ} {N : ℕ → ℕ}
    {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis I ℝ X)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}

theorem price (h : Meet.Trajectory.Growth l (fun s => layer (R s)))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in late l N, ∀ t : ℕ, t ≤ z.2 → ∀ i ≤ k,
      pullPrice b (Actual.Window.direction R (fun _ => (t:ℤ)) z.1) i ≤ exp (ε*z.2) := by
  let L := ContinuousLinearMap.fst ℝ X (Y →L[ℝ] ℝ)
  let Z := fun s i => L.compFormalMultilinearSeries (layer (R s) i)
  have hz : Meet.Trajectory.Growth l Z := by
    intro n
    exact ((Meet.Trajectory.Mild.const l ‖L‖).mul (h n).norm).mono
      (.of_forall fun s i => L.norm_compContinuousMultilinearMap_le (layer (R s) i n))
  suffices ∀ᶠ z in late l N, ∀ i ∈ range (k+1), ∀ t : ℕ, t ≤ z.2 →
      pullPrice b (Actual.Window.direction R (fun _ => (t:ℤ)) z.1) i ≤ exp (ε*z.2) from
    this.mono fun _ hn t ht i hi => hn _ (mem_range_succ_iff.mpr hi) t ht
  apply (eventually_all_finset _).mpr
  intro i _
  obtain ⟨C,hC,he⟩ := price_mild b hz i _ (half_pos hε)
  filter_upwards [Lag.Panel.late_gain (half_pos hε) C,late_stage.eventually he] with z hc hs t ht
  have hu := (Real.le_norm_self _).trans (hs (t:ℤ))
  have hh : pullPrice b (Actual.Window.direction R (fun _ => (t:ℤ)) z.1) i ≤
      C * exp (ε/2*t) := by simpa only [Meet.Green.discount,Int.natAbs_natCast] using! hu
  refine hh.trans ((mul_le_mul hc (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ht) (half_pos hε).le)) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
