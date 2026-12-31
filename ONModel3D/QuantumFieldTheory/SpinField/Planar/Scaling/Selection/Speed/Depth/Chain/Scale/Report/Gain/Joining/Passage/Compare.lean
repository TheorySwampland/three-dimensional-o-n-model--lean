module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Standing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Opening

/-! The same stationary and moving potentials yield the feedback
improvement and the logarithmic opening on the requested filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Carrier.Tier (Route)
open Carrier.Balance (Schedule)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open MeasureTheory NonGaussian
open Carrier.Spin.Drive (Backing Exchange Builds)
open Carrier.Tier (Respects)
open Gain.Interior (Available)
open Reflect.Actual (Answers Outcome)
open Reflect.Window (Standing)
open Selection.Meet (PositiveScale)

universe u

theorem paired_outcome {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε₀ > (0:ℝ), ∀ {A I : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Fintype I] {m N M : ℕ}
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
      {η κ δ ε γ₀ a α D : ℝ} {hκ : 0 < κ} {l l₀ : Filter ℕ} {w : ℕ → ℝ}
      {β : Group3 →* Equiv.Perm A} {μ : Schedule} {r : Route A (Word A m)}
      {q z : ℕ → Letters A} {f g : ℕ → ∀ j, Word A j → ℝ}
      {E : Detector A X} {v : Letters A} {hfix : K.push v = v} {hh : Homogeneous v}
      {h₀ : ∀ S x, 0 < entries v S x} {hN : E.sites ⊆ box N},
      Builds I β l₀ q hfix hh h₀ hN γ₀ → 0 < γ₀ → ε ≤ ε₀ →
      Available ν hc ε l₀ w (Report.layers q) → (0:Site) ∉ K.cell → 0 < m →
      PositiveScale l₀ w → Reserve l₀ w → l₀ ≤ atTop →
      Exchange ν η → r.kernel = Meet.Terminal.rule hc 0 → Respects β K → κ ≤ 1 → δ ≤ η →
      Backing β ν hc hκ δ μ r l₀ q g → Answers K β r κ l₀ q g →
      l ≤ l₀ → 0 < M → 0 < a → Lower v a →
      Report.Track l w K v (fun i _ => z i) a → Report.Track l w K v (Report.layers q) a →
      0 < α → 0 < D → Standing β K r κ α D l w M z f → Paired β K hκ μ r l z f →
      Improve l w M E (fun i _ => z i) (Report.layers q) ∧
      Outcome l w M (fun i _ => z i) (Report.layers q) := by
  obtain ⟨ε₀,hε₀,hi⟩ := Spin.Drive.improve.{u} hν
  refine ⟨ε₀,hε₀,?_⟩
  intro A I _ _ _ _ _ m N M X _ _ _ K hc η κ δ ε γ₀ a α D hκ l l₀ w β μ r q z f g E v hfix hh h₀ hN
    hbuild hγ hε ha ho hm hw hr ht hx hk hres hκ' hδ hb ha' hl hM ha₀ hv hp hq hα hD hz hpr
  have hsrc := hpr.source hx hk hres hκ' hδ (hb.moving hw hr hl ht 0) (hb.along hw hr hl ht)
  obtain ⟨hu,hn⟩ := hi hc hbuild hγ hε (fun L W => (ha L W).filter_mono hl)
    ho hm ha₀ hv hp hq hw hr hl ht hM hsrc
  exact ⟨hu,(ha' hw hr hl M).2 hα hD hz hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
