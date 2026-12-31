module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Physical

/-! The prepared channel supplies the accepted steps on every
axis. The detector in the stationary chart fixes one displacement
before any visiting subsequence or long period is selected. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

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
theorem along_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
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
      ∃ (G : ℝ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ q, v.K.push q = q → Lower q κ) ∧ Envelope G ℓ ∧
      (∀ i, Bound G β (measurement ν S p i ∘ spacing)) ∧
      (∃ r : ℕ → Modes v, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] x) ∧
      let w := Speed.cost G β s₀ ℓ
      let a := Radial.Measured.cost x w 1
      Uniform l w 2 ∧ Reserve l w ∧ Meet.PositiveScale l a ∧ Reserve l a ∧
      (∀ {l'}, l' ≤ l → ∀ k, Track l' a v.K v.q (fun i => Y (i+k)) κ) ∧
      ∀ ξ : ℝ, β < ξ → ∃ J : ℕ → ℝ, Common l w J ∧ Common l a J ∧
        (∀ᶠ i in l, J i ≤ (time s₀ ℓ i)^ξ) ∧
        ∀ i j, J i ≤ (Nat.dist i j : ℝ) + J j := by
  intro s₀ ℓ l q Y x
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hu.wide
  have ha : ∀ᶠ i in l, accepted ν g m ((width m:ℝ)^Δ) t L i :=
    (on_axis hν hS hp hQ hc hm L).eventually (hu.ready 0)
  refine ⟨ha,?_⟩
  have hfix := v.fixed
  rw [hv.channel] at hfix
  have hl : ∀ U z, Tendsto (fun i => entries (q i) U z) l (𝓝 (entries v.q U z)) := by
    intro U z
    simpa only [move,add_zero,Int.toNat_natCast] using hv.words L 0 U z
  rw [hv.channel]
  obtain ⟨κ,hκ,hlo,hlv⟩ := Lookup.common_lower hν S h ψ ξ g m ((width m:ℝ)^Δ) t hD
  obtain ⟨G,_,_,_,hG,hb,hx,hun,hre,hsc,hra,htr,hJ⟩ :=
    Lookup.physical hν hS hp hH hβ hβ' hw hu.joint.rule hm hD ha hfix hl s.coordinates.detector
  refine ⟨G,κ,hκ,hlv,hG,hb,hx,hun,hre,hsc,hra,?_,hJ⟩
  intro l' hl' k
  exact ⟨fun _ _ => hlo L _,(htr hl' k).limit,(htr hl' k).push⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
