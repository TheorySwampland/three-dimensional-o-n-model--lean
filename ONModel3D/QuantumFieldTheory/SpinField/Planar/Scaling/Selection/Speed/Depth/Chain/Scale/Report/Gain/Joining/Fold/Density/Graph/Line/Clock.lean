module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Husk

/-! Keep the time of the lower endpoint of a bridge. Both the direct and the opposite orientations have at most linear cost in the number of marked steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

open Network.Flow (Fit Tuning)
open Shift (stamp)
open Real (logb)
variable {N : Tuning κ}

def start (F : Frame κ) (N : Tuning κ) (out : Bool) (a : ℤ) (j : ℕ) : ℤ :=
  if out then a else a - N.core - ((j+1)*F.long : ℕ)

omit [MeasurableSpace P] in
theorem delay_start (F : Frame κ) (N : Tuning κ) (out : Bool) :
    Delay (fun a (_ : P) j => start F N out a j) := by
  refine ⟨N.core+F.long,F.long,fun a _ j => ?_⟩
  change (start F N out a j).natAbs ≤ _
  rw [start,Nat.add_mul,Nat.one_mul,Nat.mul_comm j F.long]
  split <;> omega

omit [MeasurableSpace P] in
theorem delay_bridge (h : Fit F) (N : Tuning κ) (out : Bool)
    (i k : Fin F.ends.count) :
    Delay (fun a (_ : P) j =>
      stamp F (start F N out a j,F.bridge i k (j+1))) := by
  obtain ⟨C,hC⟩ := Reconcile.lag_bound h
  refine ⟨C+N.core+F.long,F.long,fun a _ j => ?_⟩
  have ht := (hC i k j).1
  rw [Reconcile.bridgeLag,Nat.add_mul,Nat.one_mul,Nat.mul_comm j F.long] at ht
  change (Reconcile.clock F i k (j+1) + start F N out a j).natAbs ≤ _
  rw [start,Nat.add_mul,Nat.one_mul,Nat.mul_comm j F.long]
  split <;> omega

theorem period_upper (h : 8 < F.period) (v : Flow.Family) (j : ℕ)
    (hb : Flow.breadth F.ratio.val v.2 ≤ 8 * F.ratio.val^j) :
    Flow.period F.ratio.val F.period v ≤ ((F.long*j:ℕ):ℤ) := by
  rcases (Flow.breadth_nonneg F.ratio.val v.2).eq_or_lt with hz|hz
  · rw [Flow.period,← hz,Real.logb_zero,Int.floor_zero]
    exact Int.natCast_nonneg _
  have hu := Real.logb_le_logb_of_le F.period_gt hz hb
  have hr : logb F.period (F.ratio.val^j) = ((F.long*j:ℕ) : ℝ) := by
    change logb _ ((F.period^F.long)^j) = _
    rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one F.period_gt,mul_one,
      Nat.cast_mul,mul_comm]
  have he : logb F.period 8 < 1 := by
    rw [Real.logb_lt_iff_lt_rpow F.period_gt (by norm_num),Real.rpow_one]
    exact h
  rw [Real.logb_mul (by norm_num) (pow_pos F.ratio.property _).ne',hr] at hu
  refine (Int.floor_mono hu).trans ?_
  rw [Int.floor_add_natCast]
  have ht : ⌊logb F.period 8⌋ ≤ 0 := not_lt.mp (mt Int.floor_pos.mp he.not_ge)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
