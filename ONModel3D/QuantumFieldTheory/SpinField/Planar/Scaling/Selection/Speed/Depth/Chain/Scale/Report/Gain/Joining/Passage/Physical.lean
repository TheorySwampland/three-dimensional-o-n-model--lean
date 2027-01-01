module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Shift

/-! Record the actual dilation envelope and the common graph depth
at the scale used for both stationary and successive comparisons. -/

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
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {c : Spacing} {ψ : RealTest}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {v : Model Q Δ m (A × Tag.Bits)} {H : ℝ → ℝ} {β : ℝ}

set_option maxHeartbeats 700000 in
theorem comparison_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hH : Envelope H 1) (hβ : 0 < β) (hβ' : β < 1)
    (hw : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hu : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    {B C χ : ℝ} (hD : Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B C χ D)
    (hv : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v) (s : Stationary v) (L : ℕ) :
    let s₀ := Real.log (width L)
    let ℓ := Real.log (width m)
    let l := axis ν S p Q m L
    let q := Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L
    let Y := layers q
    let x := Layer.displacement s.coordinates.detector Y
    (∀ᶠ i in l, accepted ν g m ((width m:ℝ)^Δ) t L i) ∧
      ∃ (G : ℝ → ℝ) (κ : ℝ), Envelope G ℓ ∧
      (∀ i, Bound G β (measurement ν S p i ∘ spacing)) ∧
      (∃ r : ℕ → Modes v, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] x) ∧
      let w := Speed.cost G β s₀ ℓ
      let a := Radial.Measured.cost x w 1
      Uniform l w 2 ∧ Reserve l w ∧ Sampling v.K v.q l a κ q ∧
      ∀ ξ : ℝ, β < ξ → ∃ J : ℕ → ℝ, Common l w J ∧ Common l a J ∧
        (∀ᶠ i in l, J i ≤ (time s₀ ℓ i)^ξ) ∧
        ∀ i j, J i ≤ (Nat.dist i j : ℝ) + J j := by
  intro s₀ ℓ l q Y x
  obtain ⟨ha,G,κ,hκ,hlo,henv,hb,hx,hu',hr,hp',hr',htr,hJ⟩ :=
    along_axis hν hS hp hQ hc hH hβ hβ' hw hu hD hv s L
  exact ⟨ha,G,κ,henv,hb,hx,hu',hr,⟨hκ,v.fixed,hlo,hp',hr',htr⟩,hJ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
