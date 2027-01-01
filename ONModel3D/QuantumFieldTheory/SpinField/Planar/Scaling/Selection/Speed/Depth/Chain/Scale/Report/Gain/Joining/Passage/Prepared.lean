module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Concurrent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Trace

/-! Use the price and sample on the chosen axis to obtain one
family of rows for every visit subfilter and every ordering of
the comparisons. The same envelope and depth remain available
for the long template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Chain.Scale.Report.Gain.Joining.Passage (Sampling)
open Critical Filter NonGaussian Reference Stress
open Letter.Packet.Field
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Restart (joint)
open Chain.Scale.Report (layers Track)
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Experiment (Assembled Visits)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Radial.Magnetic.Actual.Bridge (TracedAdmits TracedRows)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {c : Spacing} {ψ : RealTest}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {v : Model Q Δ m (A × Tag.Bits)} {H : ℝ → ℝ} {β : ℝ}

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5120 in
theorem prepared_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hH : Envelope H 1) (hβ : 0 < β) (hβ' : β < 1)
    (hw : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hu : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    {B C χ : ℝ} (hD : Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B C χ D)
    (hv : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v) (s : Stationary v)
    {route : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)} {η' : ℝ} (L : ℕ)
    (had : TracedAdmits ν ε η') (hr : Assembled hν S p c v (Meet.Restart.Tagged.reader h ψ ξ)
      (Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D) s.coordinates.detector ε η' route) :
    let s₀ := Real.log (width L)
    let ℓ := Real.log (width m)
    let l := axis ν S p Q m L
    let q := Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L
    let Y := layers q
    let x := Layer.displacement s.coordinates.detector Y
    l.NeBot ∧ (∀ᶠ i in l, accepted ν g m ((width m:ℝ)^Δ) t L i) ∧
      ∃ G : ℝ → ℝ, Envelope G ℓ ∧
      (∀ i, Bound G β (measurement ν S p i ∘ spacing)) ∧
      (∃ r : ℕ → Modes v, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] x) ∧
      let w := Speed.cost G β s₀ ℓ
      let a := Radial.Measured.cost x w 1
      Uniform l w 2 ∧ Reserve l w ∧
      ∃ (F : ℕ → ∀ j, Word (A × Tag.Bits) j → ℝ) (b : ℝ) (hb : 0 < b),
      Sampling v.K v.q l a b q ∧
      Nonempty (Visits hν S p Q Δ c L v.U.letter v.K (Meet.Restart.Tagged.reader h ψ ξ) v.W route q b η') ∧
      (∀ μ : Schedule, ComparisonData ν v.interior v.U.letter route v.q l q
        s.coordinates.detector ε η' hb μ a F) ∧
      TracedRows s l a q hb route F ∧
      ∀ ξ : ℝ, β < ξ → ∃ J : ℕ → ℝ, Common l w J ∧ Common l a J ∧
        (∀ᶠ i in l, J i ≤ (time s₀ ℓ i)^ξ) ∧
        ∀ i j, J i ≤ (Nat.dist i j : ℝ) + J j := by
  intro s₀ ℓ l q Y x
  obtain ⟨b₀,hb₀,_,hvs⟩ := hr.visits L
  obtain ⟨hn,ha,G,hG,hb,hx,hs,hr',⟨L₀,⟨W⟩⟩,F,b,hp',hle,ht,hf,hJ⟩ :=
    concurrent_axis hν hS hp hQ hc hH hβ hβ' hw hu hD hv s L hb₀ (hr.aligned L)
  refine ⟨hn,ha,G,hG,hb,hx,hs,hr',F,b,hp',ht,hvs hp' hle,hf,?_,hJ⟩
  obtain ⟨J,_,ha',_,hl⟩ := hJ 1 hβ'
  have hm : 0 < m := (show 1 ≤ 2 by decide).trans hu.wide
  exact Radial.Magnetic.Actual.Bridge.traced_rows s hν hS hp hQ W had ht hf ha' hl
    v.omitted hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
