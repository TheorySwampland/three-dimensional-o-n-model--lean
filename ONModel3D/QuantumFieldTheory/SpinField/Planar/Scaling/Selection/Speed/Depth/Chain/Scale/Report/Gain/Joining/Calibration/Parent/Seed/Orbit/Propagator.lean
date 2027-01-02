module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Propagate

/-! Commute the true point and empty propagators simultaneously on the same stationary samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

universe uΞ

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint FieldChart FieldPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} {g : τ → (Fin r → ℝ) → ℝ}


open Experiment.Price (rotate)
open Border (Crosses)

variable {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    {hμ : μ.val ≤ 1/10}
    {I : Type uΞ} {l₀ : Filter I} {z : I → ℝ}
    {t J V}

set_option maxHeartbeats 2500000 in
theorem OnArc.propagators (h : OnArc.{uΞ} t J V g μ hμ x γ)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) :
    let s₁ := t.result.solution
    let y₁ := t.gain.down ∘ (x ∘ γ)
    ∀ᶠ i in l₀, ∀ g₁,
      let W₀ := Start.Contact.raw t.frame t.result.table μ y₁ (z i)
      Crosses (rotate sp e g₁) ((t.frame.propagator s₁.ladder rfl s₁.climb rfl).form W₀) ∧
      Crosses (rotate sp e g₁)
        ((t.frame.propagator s₁.ladder rfl (t.frame.flat t.result.table) rfl).form W₀) := by
  intro s₁ y₁
  have hy : AnalyticAt ℝ y₁ 0 := (t.gain.down.analyticAt _).comp h.2.1
  have hbase : y₁ 0 = t.frame.slice t.result.table μ.width := by
    rw [show y₁ 0 = t.gain.down ((x ∘ γ) 0) from rfl,h.1,t.gain.down_slice]
  have ht := hy.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  rw [hbase] at ht
  have hp := h.ordinary hz he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hs⟩ := h
  filter_upwards [hp,hs I l₀ z hz he,ht.eventually (Border.bridge t.result.table μ),
    ht.eventually (Slot.ladder_entries t.result.table μ t.result.valid.paid),
    ht.eventually (Border.converges s₁ s₁.climb rfl μ),
    ht.eventually (Border.converges s₁ (t.frame.flat t.result.table) rfl μ)]
    with i hD hi he₁ he₂ hc hq g₁
  obtain ⟨⟨⟨T⟩,hsgn⟩,_⟩ := hi
  have hl := Border.levels T hsgn he₂ g₁
  let W₀ := Start.Contact.raw t.frame t.result.table μ y₁ (z i)
  exact ⟨Border.propagate s₁ s₁.climb rfl W₀ (hD.1 g₁) hl hD.2.1 he₁ hc,
    Border.propagate s₁ (t.frame.flat t.result.table) rfl W₀ (hD.1 g₁) hl hD.2.1 he₁ hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
