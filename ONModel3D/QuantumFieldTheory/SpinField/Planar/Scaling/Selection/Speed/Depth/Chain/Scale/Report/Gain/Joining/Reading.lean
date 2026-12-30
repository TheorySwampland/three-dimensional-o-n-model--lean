module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Initial

/-! Stationary comparisons from one realization. All three conclusions
refer to the same letter probability, including for an analytic zero
away from the initial magnetic cluster point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter MeasureTheory Reference Critical NonGaussian
open Carrier Reflect.Readout
open Meet.Restart Tagged.Omit
open Recovery.Letter.Restart.Symmetry (Group3 site Invariant Adapted bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] {β : Group3 →* Equiv.Perm A}

/-- Symmetry is tested on source germs at the chosen parameter. -/
def Cubic (G : Source) : Prop :=
  ∀ (a : Group3) f, G (spatial a.1 (internal a.2 f)) =ᶠ[𝓝 0] G f

theorem cubic_field {G : Source} {μ : FieldLaw 2} (hg : Generates G μ) (hc : Cubic G)
    (a : Group3) : MeasurePreserving (transform a) μ.toMeasure μ.toMeasure :=
  hg.preserving ((spatial a.1).comp (internal a.2)) (hc a)

section TaggedSensor
open Recovery.Letter
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε d : ℝ} {q r : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ψ : RealTest}

theorem tagged (h : Tag.Fits ν ε f R e d) (ha : Adapted f R β) (hψ : Invariant ψ)
    (freq : ℝ) : Turns (bits β) (Tagged.reader h ψ freq) := by
  intro u ω i w
  change (Tag.channel e R freq (Vector.read (Tag.tests ψ f)
    ((transform u ω).comp (Reference.translate i)))).mass ((bits β u).symm w) =
      (Tag.channel e R freq (Vector.read (Tag.tests ψ f)
        (ω.comp (Reference.translate (site u.1 i))))).mass w
  rw [transformed_read ha hψ]
  exact ha.tagged u e freq _ _

end TaggedSensor

variable [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {U : Reader A} {G : Source}
    {w : Table A} {μ : FieldLaw 2} {p : Letters A}

/-- All constants in this implication precede the choices of readings,
their supports and their separation. -/
theorem reading (h : Realization K U G w μ p) (hk : Tier.Respects β K)
    (hi : Meet.Mixing.Interior K) (hU : Tight U) (hu : Turns β U)
    (ht : Translation G) (hc : Cubic G) (hm : Mirrors μ) :
    Tier.Symmetric β p ∧ Reflected p β ∧
      ∀ {d c J : ℝ}, 0 < d → d ≤ 1 → 0 < c → 0 < J → Remote μ d c J → Separated p d c J := by
  have hs := U.homogeneous h.magnetic ht
  refine ⟨symmetric h hk (hu.symmetric (cubic_field h.magnetic hc)),
    reflected h hi hk (reflected_draw hU hu hm hs),?_⟩
  intro d c J hd h₁ hc' hJ hr
  exact separated h hi (separated_draw hr hU hs hd h₁ hc' hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
