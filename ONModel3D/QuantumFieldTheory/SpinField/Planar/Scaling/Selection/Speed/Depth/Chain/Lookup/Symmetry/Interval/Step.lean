module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet

/-! Place the one-step error and the two-point estimate on the
same rescaled field, with precisely the initial tagged reader. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Critical MeasureTheory Filter Stress NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Sensor (step)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] {ρ : Group3 →* Equiv.Perm A}
    {q r m n : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ t freq θ B : ℝ} {g : ↥(box n) → RealTest} {h : Tag.Fits ν ε f R e d}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

theorem step_control (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hψ : Stair.Interior ψ)
    (ha : Adapted f R ρ) (hi : Invariant ψ)
    (hr : ∀ᶠ l in Meet.Restart.joint hν S p Q c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t l)
    (he : Lookup.Wall.Contract hν S (Q.map fun ω => c.val • ω) Δ ψ f e freq δ t g m θ D)
    (hm : ∀ᶠ l in Meet.Restart.joint hν S p Q c, Tag.Match ν B
      (row h ψ freq g m ((width m:ℝ)^Δ) D l 0)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m 0) l))) :
    let π := Q.map fun ω => c.val • ω
    let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
    let T := reader h ψ freq
    FiniteReadout (bits ρ) T ∧ Controls π (bits ρ) T δ θ Γ ∧
      distance π (Γ T) T ≤ Real.sqrt (2*B) := by
  intro π Γ T
  refine ⟨initial h hψ ha hi freq,comparison hν hS hp hQ hΔ hc hψ h ρ hr he,?_⟩
  apply distance_mean
  exact field_match hν hS hp hQ hΔ hc hψ 0 hm

variable [MeasurableSingletonClass A] [Nonempty A] {η γ τ : ℝ}

theorem prepared (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) {hψ : Stair.Interior ψ}
    (ha : Adapted f R ρ) (hi : Invariant ψ)
    (u : Prepared hν hS p Q Δ c h hψ ρ freq θ δ τ η γ t g D m) :
    let π := Q.map fun ω => c.val • ω
    let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
    let T := reader h ψ freq
    FiniteReadout (bits ρ) T ∧ Controls π (bits ρ) T δ γ Γ ∧
      distance π (Γ T) T ≤ Real.sqrt (2*τ) := by
  intro π Γ T
  obtain ⟨ht,hg,hb⟩ := step_control hν hS hp hQ hΔ hc hψ ha hi (u.ready 0)
    u.contraction (fixed_match u.joint.rule u.ready 0)
  have hm : min d (min (min τ (δ/2)) θ) ≤ τ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  exact ⟨ht,hg,hb.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm zero_le_two))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
