module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.Ring

/-! Every earlier time in the late filter is itself an actual visit. The pullback price on these visits grows more slowly than any fixed positive exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Filter Meet Module TreeJet
open Meet.Weight (actual)
open Meet.Trajectory (layer)
open Meet.Resolvent (Sequence)
open Real (exp)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {N : ℕ → ℕ}
    {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis I ℝ X)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}

def previous (a : ℕ × ℕ) := move (-(a.2:ℤ)) a.1

theorem late_bound : ∀ᶠ z in late l N, z.2 ≤ N z.1 := by
  rw [late,eventually_inf_principal]
  exact .of_forall fun _ h => h

theorem lower_time (hw : PositiveScale l w) (hJ : Depth.Common l w J) :
    Tendsto previous (late l (actual w J)) l := by
  intro P hP
  change ∀ᶠ z in late l (actual w J), previous z ∈ P
  have h := hJ.contains hw (show ∀ᶠ s in l, s ∈ P from hP) 1
  filter_upwards [late_bound,late_stage.eventually h] with z hz hs
  rw [one_mul] at hs
  exact Depth.inside ((show Nat.dist z.1 (previous z) ≤ actual w J z.1 by
    unfold previous move Nat.dist; omega).trans_lt (Nat.cast_lt.mp hs))

theorem late_gain {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ z in late l N, C ≤ exp (ε*z.2) :=
  late_high.eventually ((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε)).eventually_ge_atTop _)

theorem late_price (h : Meet.Trajectory.Growth l (fun s => layer (R s)))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in late l N, ∀ i ≤ k,
      pullPrice b (Actual.Window.direction R (fun _ => -(z.2:ℤ)) z.1) i ≤ exp (ε*z.2) := by
  suffices ∀ᶠ z in late l N, ∀ i ∈ range (k+1),
      pullPrice b (Actual.Window.direction R (fun _ => -(z.2:ℤ)) z.1) i ≤ exp (ε*z.2) from
    this.mono fun _ hz i hi => hz _ (mem_range_succ_iff.mpr hi)
  apply (eventually_all_finset _).mpr
  intro i _
  obtain ⟨C,_,he⟩ := actual_price b h i (half_pos hε)
  filter_upwards [late_gain (half_pos hε) C,late_stage.eventually he] with z hz hs
  refine (hs z.2).trans ((mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
