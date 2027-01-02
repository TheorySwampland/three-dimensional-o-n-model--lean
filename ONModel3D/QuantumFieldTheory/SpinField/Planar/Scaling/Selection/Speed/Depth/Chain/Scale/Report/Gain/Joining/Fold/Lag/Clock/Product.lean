module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Arms
import Mathlib.Tactic.Ring

/-! The bridge and the right inverse have distinct time arguments. Keep the entire compensated ladder in the first input of a bounded bilinear map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Finset Network
open Flow.Joint.Density (bridgeMatrix)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)

abbrev Ladder (κ : Type) [MeasurableSpace κ] := Table.Map (ℕ × (κ × κ))

abbrev Dual (κ : Type) [Fintype κ] := (κ → ℝ) →L[ℝ] κ → ℝ

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

def projectWeight (q : κ × κ) : Table.Map (ι × ι) :=
  Flow.bounded fun p => B.fold (p.1,q.1) * B.spread (q.2,p.2)

def projectColumn (q : κ × κ) (i : κ) : Ladder κ →L[ℝ] Ladder ι :=
  Flow.pullback (fun p => (p.1+1,q.1,i)) .of_discrete (fun p => projectWeight B q p.2) .of_discrete
    (norm_nonneg (projectWeight B q)) fun p => Table.norm_eval_le (projectWeight B q) p.2

section

variable {A G H I : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype I]

def aggregate (f : I → A →L[ℝ] G →L[ℝ] H) : A →L[ℝ] G →L[ℝ] H :=
  ∑ i, f i

theorem aggregate_apply (f : I → A →L[ℝ] G →L[ℝ] H) (x : A) (y : G) :
    aggregate f x y = ∑ i, f i x y := by
  rw [aggregate,_root_.sum_apply,_root_.sum_apply]

end

def multiply : Ladder κ →L[ℝ] Dual κ →L[ℝ] Ladder ι :=
  aggregate fun q : κ × κ => aggregate fun i : κ =>
    (StrongDual.smulRightL ℝ (Dual κ) (Ladder ι) (Flow.entry i q.2)).comp (projectColumn B q i)

theorem multiply_entry (M : Ladder κ) (D : Dual κ) (j : ℕ) (a c : ι) :
    multiply B M D (j,a,c) = ∑ q : κ × κ,
      (∑ i, M (j+1,q.1,i) * Flow.entry i q.2 D) * (B.fold (a,q.1) * B.spread (q.2,c)) := by
  change Table.eval (j,a,c) (multiply B M D) = _
  simp only [multiply,aggregate_apply,map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change Flow.entry i q.2 D * (projectWeight B q (a,c) * M (j+1,q.1,i)) = _
  rw [projectWeight,Flow.bounded_finite]
  ring

theorem multiply_arm (j : ℕ) (a c : ι) (θ : ℤ → Table.Map F.Tone)
    (M : Ladder κ) (D : Dual κ)
    (hm : ∀ i k, M (j+1,i,k) =
      F.rung (j+1) * bridgeMatrix F (Reconcile.byPeriod o u j θ) (j+1) i k)
    (hd : ∀ i k, Flow.entry i k D = B.twin.form (Reconcile.byPeriod o u j θ) (i,k)) :
    armRead j a c (multiply B M D) = arm B u j a c θ := by
  change (1/2:ℝ)^j * ((1/2:ℝ)^j * multiply B M D (j,a,c)) = _
  rw [multiply_entry,arm,mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Reconcile.timed,Reconcile.openArm,← compensation F j]
  simp only [hm,hd,mul_assoc,← mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
