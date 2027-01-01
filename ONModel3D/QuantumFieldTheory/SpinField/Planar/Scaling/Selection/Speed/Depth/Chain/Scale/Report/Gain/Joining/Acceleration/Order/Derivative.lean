module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Partial

/-! The actual linear part of a moving update has the same
locality as its first registered coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Network Network.Flow
open Acceleration.Bundle (Activity Sheet Pair view)
open Support (Space)
open Register (Packet output)
open scoped Classical

variable {κ L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a N i j d : ℕ} {W W' : Set Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Cluster (Scheme Paid)
variable (g : Scheme F u r H δ m a) (hp : Paid F η a m H ε q)

variable (T : ℝ → Slot.Mass F u →L[ℝ] Slot.Mass F u)
    (hT : AnalyticAt ℝ (fun t => Bundle.duplicate F u r (T t)) 0)
    (hj : j < N/2)

local notation "A" => Activity F u r
local notation "M" => Bundle.duplicate F u r
local notation "S" => Bundle.Expansion.series (Turn.Draw.expansion g η hp)
local notation "step" => Multi.substitute S (fun t => M (T t))

include hT hj


theorem derivative (x y : A) (h : (x,y) ∈ graph F u r q (cone m N (i+1) j)) :
    (fderiv ℝ (Function.uncurry step) 0 (0,x),
     fderiv ℝ (Function.uncurry step) 0 (0,y)) ∈ graph F u r q (cone m N i (j+1)) := by
  let f := fun t => M (T t)
  let L := continuousMultilinearCurryFin1 ℝ (ℝ × Pair F u r) A ((S).terms 1)
  let R := L.comp ((ContinuousLinearMap.inr ℝ ℝ (Pair F u r)).comp (f 0))
  have hR (v : A) : (S).terms 1 (fun _ => (0,f 0 v)) = R v := by
    change _ = continuousMultilinearCurryFin1 ℝ (ℝ × Pair F u r) A ((S).terms 1) (0,f 0 v)
    rw [continuousMultilinearCurryFin1_apply]
    exact congrArg ((S).terms 1) (funext fun i => by fin_cases i; rfl)
  obtain ⟨c,hc⟩ := Multi.substitute_error S f hR
  have he := Menu.partial_eq (Multi.substitute_analytic S f hT).hasStrictFDerivAt
    (Multi.substitute_zero S f 0) hc
  change (fderiv ℝ (Function.uncurry (Multi.substitute S f)) 0 (0,x),
      fderiv ℝ (Function.uncurry (Multi.substitute S f)) 0 (0,y)) ∈ _
  rw [he,he,← hR,← hR]
  intro Y hn hy
  exact ((Turn.Draw.expansion g η hp).reading hn _ _).trans
    ((transfer_eq g hp hj h (T 0) hy 1).trans ((Turn.Draw.expansion g η hp).reading hn _ _).symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
