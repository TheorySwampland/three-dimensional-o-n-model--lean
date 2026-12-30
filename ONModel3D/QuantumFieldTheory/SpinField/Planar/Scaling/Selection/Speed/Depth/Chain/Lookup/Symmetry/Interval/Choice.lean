module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Rebase

/-! Choose one line and both tolerances for every subsequent
realization of the tagged channel, including the normalized field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Critical MeasureTheory Filter Stress NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Sensor (step)
open Equator.Rigid (normalizedLaw)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ρ : Group3 →* Equiv.Perm A} {q r : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ s₀ C : ℝ}

theorem arrange (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (w : Letter.Packet.Field.Radial.System Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (ha : Adapted f R ρ)
    (hi : Invariant ψ) (freq : ℝ) (hs₀ : 0 < s₀) (hδ : 0 < δ) (hC : 0 ≤ C) :
    let T := reader h ψ freq
    let π := Q.map fun ω => c.val • ω
    ∃ κ > (0:ℝ), ∃ U, let a := radius s₀ κ δ
      Segment (bits ρ) T (T.law 0) s₀ κ δ a U ∧
      ∃ τ₀ > (0:ℝ), ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4),
        ∀ {n m : ℕ} {g : ↥(box n) → RealTest}
          {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
          {θ τ η γ t : ℝ}, τ ≤ τ₀ → γ ≤ γ₀ →
        Prepared hν hS p Q Δ c h hψ ρ freq θ δ τ η γ t g D m →
        let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
        (∀ ℓ, Projection π T U s₀ a C Γ ℓ → Estimate s₀ a (fun s => ℓ (Γ (U s)))) ∧
        ∀ ℓ, Projection (normalizedLaw Q) (rebase Q c T)
          (fun s => rebase Q c (U s)) s₀ a C Γ ℓ →
          Estimate s₀ a (fun s => ℓ (Γ (rebase Q c (U s)))) := by
  intro T π
  obtain ⟨κ,hκ,hb⟩ := Meet.Restart.Tagged.lower h ψ freq
  have hT := initial h hψ ha hi freq
  obtain ⟨U,hU⟩ := segment hT (zero_invariant hT) hs₀ hκ hδ hb
  obtain ⟨τ₀,hτ₀,γ₀,hγ₀,ht⟩ := tolerance hs₀ hU.positive hC
  refine ⟨κ,hκ,U,hU,τ₀,hτ₀,γ₀,hγ₀,?_⟩
  intro n m g D θ τ η γ t hτ hγ u Γ
  obtain ⟨_,hctr,hstep⟩ := prepared hν hS hp hQ w.covariance hc ha hi u
  exact ⟨fun _ => hU.project hC hctr hstep (ht τ γ hτ hγ),
    fun _ => hU.normalized w.positive hC hctr hstep (ht τ γ hτ hγ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
