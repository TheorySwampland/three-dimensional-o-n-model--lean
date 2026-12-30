module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Stationary

/-! A single right trajectory answers the next physical level
and any stationary trial calibrated on the common route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter MeasureTheory NonGaussian Reference
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Meet (PositiveScale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (Available)
open Tier (Route Respects)
open Balance (Schedule)
open Feedback (NearBound)
open scoped Classical

universe u

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {κ : ℝ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Responds (K : Channel (width m) A) (v : Letters A) (β : Group3 →* Equiv.Perm A) (hκ : 0 < κ)
    (μ : Schedule) (r : Route A (Word A m)) (l₀ : Filter ℕ) (w : ℕ → ℝ)
    (q : ℕ → Letters A) (g : ℕ → ∀ j, Word A j → ℝ) (E : Detector A X) : Prop :=
  ∀ {l : Filter ℕ} {p : ℕ → ℤ → Letters A} {f : ℕ → ℤ → ∀ j, Word A j → ℝ}
    {M : ℕ} {a : ℝ}, l ≤ l₀ → 0 < M → 0 < a → Lower v a →
    Track l w K v p a → Track l w K v (Report.layers q) a →
    Prepared β K hκ μ r l w p f →
    Improve l w M E p (Report.layers q) ∧
    NearBound l w M p (Report.layers q) (family β f) (family β (spreadLayers g))

theorem response {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε₀ > (0:ℝ), ∀ {A I : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Fintype I] {m N : ℕ}
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
      {η κ δ ε γ₀ : ℝ} {hκ : 0 < κ} {l₀ : Filter ℕ} {w : ℕ → ℝ}
      {β : Group3 →* Equiv.Perm A} {μ : Schedule} {r : Route A (Word A m)}
      {q : ℕ → Letters A} {g : ℕ → ∀ j, Word A j → ℝ}
      {E : Detector A X} {v : Letters A} {hfix : K.push v = v} {hh : Homogeneous v}
      {h₀ : ∀ S x, 0 < entries v S x} {hN : E.sites ⊆ box N},
      Builds I β l₀ q hfix hh h₀ hN γ₀ → 0 < γ₀ → ε ≤ ε₀ →
      Available ν hc ε l₀ w (Report.layers q) → (0:Site) ∉ K.cell → 0 < m →
      PositiveScale l₀ w → Reserve l₀ w → l₀ ≤ atTop →
      Exchange ν η → r.kernel = Meet.Terminal.rule hc 0 → Respects β K → κ ≤ 1 → δ ≤ η →
      Backing β ν hc hκ δ μ r l₀ q g → Responds K v β hκ μ r l₀ w q g E := by
  obtain ⟨ε₀,hε₀,hi⟩ := improve.{u} hν
  refine ⟨ε₀,hε₀,?_⟩
  intro A I _ _ _ _ _ m N X _ _ _ K hc η κ δ ε γ₀ hκ l₀ w β μ r q g E v hfix hh h₀ hN
    hbuild hγ hε ha ho hm hw hr ht hx hk hres hκ' hδ hb l p f M a hl hM h₁ hv hp hq hpr
  have hsrc := hx.source hk hres hκ' hδ hpr (hb.moving hw hr hl ht 0) (hb.along hw hr hl ht)
  exact hi hc hbuild hγ hε (fun L W => (ha L W).filter_mono hl) ho hm h₁ hv hp hq hw hr hl ht hM hsrc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
