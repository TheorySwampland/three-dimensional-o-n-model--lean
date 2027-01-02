module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Renewal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Equation

/-! On the measured frame the full column equals the analytic column applied to its fixed projection, modulo the same measured drift as the period recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {κ ι X : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {α β γ : Wide}
    {l : Filter ℕ} {w : ℕ → ℝ} {p q : Family ℕ X (Table.Map F.Tone)}
    {v : Family ℕ X X} {U : Family ℕ X (X →L[ℝ] (ι → ℝ))} {d : ℕ → X}
    {f : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] (ι → ℝ))}

local notation "z₀" => F.slice o α.width
local notation "z₁" => F.slice o β.width
local notation "I₀" => F.widen α.val β.val
local notation "L₀" => F.widen β.val γ.val
local notation "T₀" => atTable f z₁ p

variable [FiniteDimensional ℝ X]
    {a : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))}

theorem conjugate (data : B.PeriodData)
    (hf : HasFPowerSeriesAt (Flow.Joint.Change.solution B β) f z₁)
    (D : X ≃L[ℝ] (Fin r → ℝ)) (hw : PositiveScale l w) (hd : d =O[l] w)
    (hu : BoundedCoeff l v) (h₀ : ∀ n, origin (v n) = d n)
    (h₁ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0))
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 z₁))
    (ha : Evaluates l w p (B.rates β) a)
    (hQ : Evaluates l w (derivative v) (period_power F.long) Q)
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1)))
    (hU₀ : Tendsto (fun n => origin (U n)) l (𝓝 (data.column.comp D.toContinuousLinearMap)))
    (hr : Modulo l w v U (gather_update level_operator_norm update_summable a U Q)) :
    Modulo l w v U (T₀ ⋄ outer_response data.project U) := by
  obtain ⟨hb,hs,hrhs,_⟩ := data.formulas β
  exact recover (e := B.equationAt β) (k := F.long) (rates := B.rates β)
    level_operator_norm update_summable hb hs (.of_forall hrhs) data.normalized
    D hw hd hu h₀ h₁ hp ho (B.rates_analytic β).continuousAt ha hQ hU hU' ht hU₀ hr hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current
end
