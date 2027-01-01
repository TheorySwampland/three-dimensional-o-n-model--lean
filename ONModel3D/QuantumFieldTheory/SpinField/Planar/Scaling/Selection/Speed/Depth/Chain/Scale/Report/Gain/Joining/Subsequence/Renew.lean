module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Renewal

/-! Restriction changes the test domain while preserving the
actual table, the displacement, the insertion and the correction
term coefficient by coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant MeasureTheory
open Radial.Magnetic.Word
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u b : Flow.Wide} {γ : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {step : Λ → Λ} {data : B.PeriodData}

variable {σ : ℕ → ℕ} {H' : Type*} [NormedAddCommGroup H'] {h' : X → H'}

set_option maxHeartbeats 1200000 in
def Renewal.subsequence
    (q : Renewal data u γ D f h read step Z l w z₀ z ρ d)
    (hl : l ≤ atTop) (hs : map σ atTop ≤ l)
    (h₀ : h 0 = 0) (he : ∀ᶠ x in 𝓝 0, h' x = 0 → h x = 0) :
    Renewal data u γ D f h' read step Z (map σ atTop) w z₀ z ρ d where
  raw := q.raw
  shift := q.shift
  U := q.U
  c := q.c
  rates := q.rates
  power := q.power
  axis := q.axis
  contact := ⟨q.contact.1.subsequence hl hs h₀ he,
    q.contact.2.1.weaken hs,q.contact.2.2.weaken hs⟩
  measured := q.measured.weaken hs
  initial := q.initial
  actual := q.actual
  rate := q.rate.weaken hs
  powers := q.powers.weaken hs
  column := q.column.weaken hs
  next := q.next.weaken hs
  translates := q.translates.weaken hs
  limit := q.limit.mono_left hs
  update := q.update.weaken hs
  correction := q.correction.weaken hs
  local_change := q.local_change.weaken hs
  table := q.table.filter_mono hs
  insertion := by
    obtain ⟨t,ht,hi⟩ := q.insertion
    exact ⟨t,ht,hi.weaken hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
