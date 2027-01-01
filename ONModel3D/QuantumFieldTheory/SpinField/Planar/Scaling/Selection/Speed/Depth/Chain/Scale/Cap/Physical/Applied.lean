module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Arbitrary

/-! One stationary model supplies both the arbitrary height extension
and the two ordinary velocity equations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter MeasureTheory Module Reference Letter Selection.Residue
open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram)
open Flow.Slot (table)
open Letter.Period.Magnetic.Print (scaled)
open Recovery.Letter
open UniqueCFT.Rigidity.Arc (scalar complexSeries QuotientRing)
open Selection.Path
open Radial.Magnetic.Word
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

variable {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {sp : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)} (l : Layout hν S p sp e u) (z : Stationary v)
    {σ : ℝ} (W : Fields z.coordinates (Δ+2*σ))
    {j : ℕ} {d₀ : κ → Outside →₀ ℝ}
    (g : Template sp e u z.setup.orthonormalBasis l.R l.A (width m) j
      (averaged sp.system sp.orthogonal e l.c) (averaged sp.system sp.orthogonal e d₀))
    {η θ : Flow.Wide} {H : ℝ → ℝ} {β s₀ ℓ γ δ : ℝ}
    {x : ℕ → Modes v}

local notation "R₀" => MvPowerSeries (Fin z.rank) ℝ

open Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (ReadsFirst)

variable [Nonempty κ] {k : ℕ}
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ < 1) (ha : Selection.Return.Local.Smooth.Available z.setup)
    (hs : Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^l.a)^k)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst l z W η)

local notation "f₀" => Template.withPoint (l.first.template z.setup.orthonormalBasis)

include hS hp hQ hΔ ha hs hc hk he hη hr

theorem Layout.admits {t₀ t₁ : ℝ} (hθ : 0 < θ.val) (hw : θ.val < η.val) :
    Flow.Grade.Survey.Admits (sp := sp) W z.setup.orthonormalBasis t₀ t₁ l.A (width m) := by
  obtain ⟨D,X,hd,hX,h₀,_,hD⟩ := hr
  exact Template.arbitrary W z.neutral (f₀) hd hX hc hk he hη hθ hw h₀ hν hS hp hQ
    hΔ z.outer z.inner ha hs (l.first.template z.setup.orthonormalBasis).withPoint_rows
    z.reciprocal hD

theorem Layout.compare (hw : Equator.Rigid.Measured ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hu : 0 < η.val) (hb : θ.val = η.val*(1/2))
    (hbu : θ.val < η.val) (hg : η.val < γ) (hδ : 0 < δ) (ht : γ+2*δ ≤ 1)
    (hsp : Flow.Room.Spacious g.frame g.tuning g.frame.bound) (hpr : g.PointRows)
    (hx : ∃ q : ℕ → Modes v, Tendsto q atTop (𝓝 0) ∧ q =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    {B : Module.End R₀ (κ → R₀)} {Y : Flow.Family → R₀}
    (hB : ∀ y, gram g.frame W.form (B y) = y) (hY : g.book.Printed W.form B g.frame Y)
    (h₂ : ∀ (v : Flow.Wide) i, constantCoeff (scaled g.frame Y v.val i) =
      g.frame.slice (table g.result) v.width i) :
    ∀ z₀ : ℕ → Table.Map g.frame.Tone,
      Identify.Reads hν g.frame η.val (mesh s₀ ℓ) z₀ →
      (∀ Z : (Fin z.rank → ℝ) → Table.Map g.frame.Tone,
        AnalyticAt ℝ Z 0 → Z 0 = g.frame.slice (table g.result) θ.width →
        (∀ i, complexSeries (Fin z.rank) (scaled g.frame Y θ.val i) - scalar (fun y => Z y i) ∈
          forceIdeal (fun k => complexSeries (Fin z.rank) (z.coordinates.drift k))) →
        ∃ y ρ, Returns z.setup z.coordinates g.result.data η γ
          (g.frame.widen θ.val η.val ∘ Z ∘ z.setup.orthonormalBasis.toBasis.equivFunL)
          ν S p H β s₀ ℓ z₀ y ρ x) →
      HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨D,X,hd,hX,h₁,_,hD⟩ := hr
  have hF := Template.short_bare W z.neutral (f₀) hd hX hν hS hp hQ hΔ z.outer z.inner
    ha hs (l.first.template z.setup.orthonormalBasis).withPoint_rows hc hk he
  have hG := Template.short_bare W z.neutral g hB hY hν hS hp hQ hΔ z.outer z.inner
    ha hsp hpr hc (l := 1) one_pos (pow_one _).symm
  intro z₀ h₀ ht'
  exact of_templates W z.neutral (f₀) hd hX g hν hS hp hw hQ hℓ hβ hH hv z.outer
    z.reciprocal hu hη hb hbu hg hδ ht hc hk he hY h₁ h₂ hF hG hD hx h₀ ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
