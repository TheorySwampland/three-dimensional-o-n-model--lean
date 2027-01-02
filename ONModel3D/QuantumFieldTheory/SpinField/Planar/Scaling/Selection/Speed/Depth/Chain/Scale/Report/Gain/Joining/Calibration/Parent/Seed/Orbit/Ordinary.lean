module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Faces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Column

/-! Expose the common pre-positivity motor sample on the original frame, before the high table is moved to the receiver. -/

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


open Start.Transfer.RealArc (atoms dual)
open Experiment.Price (rotate)
open scoped Ring

variable {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    {hμ : μ.val ≤ 1/10}
    {I : Type uΞ} {l₀ : Filter I} {z : I → ℝ}
    {t J V}

set_option maxHeartbeats 2700000 in
theorem OnArc.ordinary (h : OnArc.{uΞ} t J V g μ hμ x γ)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) :
    let s₁ := t.result.solution
    let y₁ := t.gain.down ∘ (x ∘ γ)
    ∀ᶠ i in l₀,
      let W₀ := Start.Contact.raw t.frame t.result.table μ y₁ (z i)
      let D₀ := Joint.Change.dual s₁ μ (y₁ (z i))
      (∀ g₀, Commute (rotate sp e g₀) D₀) ∧
      (∀ j k, s₁.twin.form W₀ (j,k) = D₀ (Pi.single k 1) j) ∧
      Start.Physical.Sums (atoms s₁) rfl W₀ ∧
      Seed.Kernel.PairInvariant t.frame ((dual s₁).form W₀) ∧
      ∀ v, Turn.Column.uniform t.frame (Start.Physical.column (atoms s₁) W₀ v) := by
  intro s₁ y₁
  let J₀ := J.atWidth t.result.solution.steady μ hμ
  have hd : AnalyticAt ℝ y₁ 0 := (t.gain.down.analyticAt _).comp h.2.1
  have hd₀ : y₁ 0 = t.frame.slice t.result.table μ.width := by
    rw [show y₁ 0 = t.gain.down ((x ∘ γ) 0) from rfl,h.1,t.gain.down_slice]
  have ht := h.2.1.continuousAt.tendsto
  rw [h.1] at ht
  have hu := hd.continuousAt.tendsto
  rw [hd₀] at hu
  have hl := hz.mono_right nhdsWithin_le_nhds
  have ho := (ht.comp hl).eventually (Seed.Kernel.observed t J₀)
  have hq := (hu.comp hl).eventually (Joint.Density.charge_form μ t.result.spread)
  have hh := (hu.comp hl).eventually (Slot.sampled_entry μ s₁.twin rfl)
  have hsum := hl.eventually (Start.Physical.series (atoms s₁) rfl hd hd₀)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hs⟩ := h
  filter_upwards [ho,hq,hh,hsum,hs I l₀ z hz he] with i hv hv' hh' hsum' hi
  obtain ⟨⟨⟨s₂⟩,hsgn⟩,_⟩ := hi
  obtain ⟨hD,hf⟩ := hv s₂ hsgn
  let W₀ := Start.Contact.raw t.frame t.result.table μ y₁ (z i)
  let D₀ := Joint.Change.dual s₁ μ (y₁ (z i))
  have hD' (j k) : s₁.twin.form W₀ (j,k) = D₀ (Pi.single k 1) j := by
    change _ = entry j k D₀
    rw [show D₀ = Joint.Change.dual s₁ μ (y₁ (z i)) from rfl,Joint.Change.dual,entry_matrix]
    exact (hh' (j,k)).symm
  refine ⟨hD,hD',hsum',?_,Seed.Kernel.atoms_uniform s₁ W₀ ?_⟩
  · rw [Seed.Kernel.clamped_eq s₁ W₀ hD']
    exact Seed.Kernel.uniform_matrix (Seed.Kernel.faces t).1 (Seed.Kernel.faces t).2 hD
  intro j
  exact ⟨_,Seed.Kernel.restore J.ends (hf (Pi.single j 1)),fun k => hv' k j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
