module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Solution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Renewal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Speed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! The same measured row supplies the period equation and the translated insertion. Keep the motion at every block size for the signed derivative computation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Closing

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

open Fold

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

theorem update (data : B.PeriodData)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hl : l ≤ atTop)
    (hu : Depth.Uniform l w₀ 2) (hn : ∀ n, 0 ≤ w₀ n)
    (hw₀ : w = Radial.Measured.cost d w₀ 1) (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (h₀ : ∀ s, R s 0 = 0)
    (hedge : Recenter.Follows l w J R v)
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
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    {Q : FormalMultilinearSeries ℝ (X →L[ℝ] X) (Flow.Seq (X →L[ℝ] X))}
    (hQ : HasFPowerSeriesAt (period_power F.long) Q 0) :
    (∀ k, Clock.Motion l w J k R d v) ∧
    BoundedCoeff l ((U₀) 0) ∧ BoundedCoeff l (fun s => (U₀) 0 (s+1)) ∧
    Translates l w d ((U₀) 0) (fun s => (U₀) 0 (s+1)) ∧
    Modulo l w v ((U₀) 0) (gather_update level_operator_norm update_summable
      (atTable a (F.slice o u.width) e.raw) ((U₀) 0) (atTable Q 0 (derivative v))) := by
  have h₁ := e.flat_drift hz hf
  have h₂ (s : ℕ) : ‖d s‖ ≤ w s := by
    rw [hw₀,Radial.Measured.cost,scale,pow_one]
    exact le_add_of_nonneg_right (hn _)
  have hd : d =O[l] w := IsBigO.of_norm_eventuallyLE (Eventually.of_forall h₂)
  have h₄ := e.uniform_speed hw hJ hnext hu hn hw₀ h₁
  have h₅ (s) : 0 ≤ w s := (norm_nonneg _).trans (h₂ s)
  have m (k : ℕ) : Clock.Motion l w J k R d v := by
    refine ⟨hw,hJ,hl,h₄,h₅,hnext,hR,h₀,hedge,hd,e.bounded,e.shift,h₁,htr,?_⟩
    intro Y _ _ P
    exact hs' P k
  have ho := (e.view.finite.first hz hf hZ 0).1
  rw [hbase] at ho
  have hE := Clock.expansion B u (m (2*F.long)) hp hfit hperiod ha e.view.bounded htp ho he
  have hU := hK.bound hw hJ
  have hV := Recenter.finite hw hJ hnext hK hg F.long_pos (Eventually.of_forall h₂) hr
  obtain ⟨ha₀,hP⟩ := rates_and_powers hw hbase hz hf hZ e.bounded e.view ha hQ
  exact ⟨m,Clock.solution (ι := ι) (U := U₀) hw F.long_pos e.bounded hd e.shift
    (lagCut_finite w J (rawColumn w J K)) hU (Recenter.next hw hJ hU) hV hs ha₀.bounded hE h₁ hL hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Closing
end
