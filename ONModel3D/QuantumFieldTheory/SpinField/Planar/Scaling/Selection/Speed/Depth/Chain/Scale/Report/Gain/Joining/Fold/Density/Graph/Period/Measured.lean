module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Closing.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Measured
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! Obtain the period relations in the two physical directions from the same measured renewal and its ordinary expansion. No graph derivative identity enters in this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : Flow.Wide}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {σ : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {axis : X ≃L[ℝ] (Fin r → ℝ)}

open Fold Lag

variable {α : Flow.Wide} {q : Family ℕ X (Table.Map F.Tone)}
    {θ δ : ℝ}


open Meet.Weight (actual threshold)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable {J w₀ : ℕ → ℝ} {T : ℕ → F.Tone → ℝ} {C₀ : ℝ}
    {graph : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    (e : Coupling.Observed l w J F u T z₀ graph C₀ D f h Z read σ d v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

local notation "U₀" => lagCut w J (rawColumn w J K)

set_option maxHeartbeats 4800000
set_option maxRecDepth 6144

theorem measured (data : B.PeriodData)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hl : l ≤ atTop)
    (hu : Depth.Uniform l w₀ 2) (hn : ∀ n, 0 ≤ w₀ n)
    (hw₀ : w = Radial.Measured.cost d w₀ 1) (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (h₀ : ∀ s, R s 0 = 0)
    (hedge : Recenter.Follows l w J R v) (hahead : Forward l w J R v)
    (hbase : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0)
    (htr : Translates l w d v (fun s => v (s+1)))
    (htp : Translates l w d e.raw (fun s => e.raw (s+1)))
    (hp : F.Paid N F.bound) (hfit : Flow.Fit F) (hperiod : 8 < F.period)
    (hK : RefinedField l w J K) (hg : Lag.Growth l w J K)
    (hr : Recenter.CommonValues l w d K)
    (hs : ∀ n M b : ℕ, OnWindow l w F.long n M b (shiftError U₀ v n))
    (hs' : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (P : Family ℕ X Y) (k n M b : ℕ),
      OnWindow l w k n M b (Ordinary.moved (lagCut w J (Ordinary.action R P)) v n))
    (he : ∀ n M : ℕ, ∀ᶠ b in atTop, ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (i : ι),
      |rawColumn w J K 0 s n (fun _ => x) y i -
        Clock.actualArms B u R e.raw (rawColumn w J K) (depth w b) s n x y i| ≤
        A * ‖w s ^ M * ‖x‖ ^ n‖ * ‖y‖)
    (hL : Tendsto (fun n => origin ((U₀) 0 n)) l (𝓝 (data.column.comp axis.toContinuousLinearMap)))

    {m : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ))}
    (hm : HasFPowerSeriesAt (B.equationAt u).period m (F.slice o u.width))
    {f' : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] (ι → ℝ))}
    (hf' : HasFPowerSeriesAt (Flow.Joint.Change.solution B u) f' (F.slice o u.width)) :
    let P := outer_response data.project ((U₀) 0)
    let M := atTable m (F.slice o u.width) e.raw
    let Z' := projected w J R data.project ((U₀) 0)
    let L := Clock.lift (ContinuousLinearMap.compL ℝ X (Fin r → ℝ) (Fin r → ℝ))
    (∀ k, Clock.Motion l w J k R d v) ∧ BoundedCoeff l ((U₀) 0) ∧
      Translates l w d ((U₀) 0) (fun s => (U₀) 0 (s+1)) ∧
      Modulo l w v ((U₀) 0) (atTable f' (F.slice o u.width) e.raw ⋄ P) ∧
      BoundedCoeff l P ∧ BoundedCoeff l M ∧
      Modulo l w v (P ⋄ (Series.identity ℕ X X + Secant.derivative v))
        ((Series.identity ℕ X (Fin r → ℝ) + M) ⋄ P) ∧
      Close l w (Z' 0) P ∧ ∀ k : ℕ, k ≠ 0 →
      ∃ A C, Ordinary.Encodes k (fun i => Z' (i:ℤ)) A ∧
        Ordinary.Encodes k (fun i => Z' (-(i:ℤ))) C ∧
        BoundedCoeff l A ∧ BoundedCoeff l C ∧
        Modulo l w v (Move.read (Fold.advance k) A)
          (Series.product L (Series.identity ℕ X (Fin r → ℝ) + M) A) ∧
        Modulo l w v C (Series.product L (Series.identity ℕ X (Fin r → ℝ) + M)
          (Move.read (Fold.advance k) C)) := by
  obtain ⟨a,ha⟩ := B.rates_analytic u
  obtain ⟨Q,hQ⟩ := period_power_analytic (G := X) F.long
  obtain ⟨hmove,hB,hB',ht,hu'⟩ := Lag.Closing.update e data hw hJ hl hu hn hw₀ hnext hR h₀
    hedge hbase hz hf hZ htr htp hp hfit hperiod hK hg hr hs hs' he hL ha hQ
  have ho := (e.view.finite.first hz hf hZ 0).1
  rw [hbase] at ho
  obtain ⟨hA,hP⟩ := rates_and_powers hw hbase hz hf hZ e.bounded e.view ha hQ
  obtain ⟨hP₀,hM⟩ := measure_period data hm axis hw (hmove 1).speed e.bounded e.shift
    (hmove 1).flat e.view.bounded ho hA hP hB hB' ht hL hu'
  have hbound := (Evaluates.field hm e.view.bounded ho hw.zero).bounded
  have hc := Current.conjugate data hf' axis hw (hmove 1).speed e.bounded e.shift
    (hmove 1).flat e.view.bounded ho hA hP hB hB' ht hL hu'
  exact ⟨hmove,hB,ht,hc,hP₀,hbound,hM,recurrence hmove hahead hB ht hbound hM⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
