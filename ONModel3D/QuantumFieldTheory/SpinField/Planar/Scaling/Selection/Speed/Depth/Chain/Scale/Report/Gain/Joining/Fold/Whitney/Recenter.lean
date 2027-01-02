module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Observed

/-! Synchronize the measured table and its successor at one graph cutoff, keeping both physical terminal values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1400000

open Filter Asymptotics Meet Meet.Weight Finset Network
open Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {w A : ℕ → ℝ} {N : ℕ → ℕ} {d : ℕ → X}
    {F : Flow.Frame κ} {p : ℕ → ℕ → F.Tone → X → Direction}
    {u : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone}
    {R : ℕ → F.Tone → ℝ} {G : Arm.Rate} {C H β : ℝ}

theorem table_data (hr : Room l w A N) (hA : 1 < F.protect)
    (hB : F.protect^2 < F.ratio.val) (hβ : 0 < β) (hcost : G.C * (G.T+G.T) ≤ F.cost)
    (hq : G.r ≤ Flow.markPrice F.ratio.val) (hs : Arm.Stage l F A N p R G C H)
    (hv : Layer.Matches l (Layer.chart F) A N (Layer.weigh F β (Arm.layers p)) u C)
    (hz : Layer.Records l F β A R z) :
    Meet.Weight.Data l (Layer.chart F) A N (Magnetic.raw (Layer.chart F) z A N u) z u := by
  have hc := G.factor.trans hcost
  have hf := hs.steps hA hB
  have hw := Layer.weigh_crude (Arm.crude hs.coarse) hc hβ.le
  have hP := Layer.price_le (zero_le_one.trans G.factor) hcost G.pos.le hq
  exact hv.data hs.initial (add_nonneg hs.expense (abs_nonneg _)) hr
    (hf.sharp hP hβ) hw hz.zero ((hs.terminal hr).terminal hβ.le hP hs.initial hr hv hz)

open Module

variable {J : ℕ → ℝ} {γ : Flow.Wide} {Λ Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    {b : Basis (Fin m) ℝ X} {f : Fin m → MvPowerSeries (Fin m) ℂ}
    {φ : X → Y} {Z : X → Table.Map F.Tone} {read : Λ → X} {step : Λ → Λ}
    {v : Family ℕ X X}

theorem Graphs.recenter (hg : Graphs l w d F p)
    (e : Coupling.Observed l w J F γ R z p C b f φ Z read step d v)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (hn : (fun s => w (s+1)) =O[l] w) (hJ : Depth.Common l w J)
    (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val) (hγ : 0 < γ.val)
    (hcost : G.C * (G.T+G.T) ≤ F.cost) (hq : G.r ≤ Flow.markPrice F.ratio.val)
    (hs : Arm.Stage l F (Meet.Weight.threshold w J) (actual w J) p R G C H) :
    Move.Translates l w d e.raw (fun s => e.raw (s+1)) := by
  have hr := Coupling.graph_room hw hJ
  have ht := Contact.shifted hw hJ le_rfl
  have hr' := reindex_room hw ht hn hJ
  have ha := table_data hr hA hB hγ hcost hq hs e.matched e.records
  have he := hg.values hw (G.factor.trans hcost) hγ.le hs.initial e.matched hs.graded ht hr hr'
  exact compare (ha.estimate hw hr) ((reindex_data ha ht).estimate hw hr') hw hd (he.common hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
