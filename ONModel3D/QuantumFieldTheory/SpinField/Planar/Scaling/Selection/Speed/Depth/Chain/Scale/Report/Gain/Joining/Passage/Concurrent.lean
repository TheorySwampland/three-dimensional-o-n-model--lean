module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Initialize

/-! The envelope and all column comparisons are chosen on the
same physical sequence. The shared lower bound precedes the schedule. -/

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
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Aligned)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {c : Spacing} {ψ : RealTest}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {v : Model Q Δ m (A × Tag.Bits)} {H : ℝ → ℝ} {β : ℝ}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5120 in
theorem concurrent_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hH : Envelope H 1) (hβ : 0 < β) (hβ' : β < 1)
    (hw : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hu : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    {B C χ : ℝ} (hD : Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B C χ D)
    (hv : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v) (s : Stationary v)
    {route : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)} {η' b₀ : ℝ} (L : ℕ) (hb₀ : 0 < b₀)
    (hr : Aligned ν v route (axis ν S p Q m L)
      (Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L) s.coordinates.detector ε η') :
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
      (∃ L₀ : ℕ, Nonempty (Radial.Magnetic.Actual.Physical.System ν v l q
        s.coordinates.detector ε L₀)) ∧
      ∃ (F : ℕ → ∀ j, Word (A × Tag.Bits) j → ℝ) (b : ℝ) (hb : 0 < b),
      b ≤ b₀ ∧ Sampling v.K v.q l a b q ∧
      (∀ μ : Schedule, ComparisonData ν v.interior v.U.letter route v.q l q
        s.coordinates.detector ε η' hb μ a F) ∧
      ∀ ξ : ℝ, β < ξ → ∃ J : ℕ → ℝ, Common l w J ∧ Common l a J ∧
        (∀ᶠ i in l, J i ≤ (time s₀ ℓ i)^ξ) ∧
        ∀ i j, J i ≤ (Nat.dist i j : ℝ) + J j := by
  intro s₀ ℓ l q Y x
  obtain ⟨ha,G,κ,henv,hb,hx,hu',hr',ht,hJ⟩ :=
    comparison_axis hν hS hp hQ hc hH hβ hβ' hw hu hD hv s L
  obtain ⟨hW,F,b,hb',hcost,hs,hf⟩ := registered_axis s hr ht hb₀
  exact ⟨nontrivial_axis hν hS hp hQ v L,ha,G,henv,hb,hx,hu',hr',hW,F,b,hb',hcost,hs,hf,hJ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
