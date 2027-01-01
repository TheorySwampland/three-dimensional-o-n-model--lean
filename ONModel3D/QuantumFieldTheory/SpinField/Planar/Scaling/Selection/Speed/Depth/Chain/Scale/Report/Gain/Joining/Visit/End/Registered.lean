module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.End.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Applied

/-! Read the analytic cylinder table and the generators from the same short and long charts. -/

@[expose] public section
noncomputable section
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


variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)]

theorem Layout.registered (hu : 0 < η.val) (hb : θ.val = η.val*(1/2))
    (hbu : θ.val < η.val) (hv : 0 < θ.val)
    (hsp : Flow.Room.Spacious g.frame g.tuning g.frame.bound) (hpr : g.PointRows)
    {B : Module.End R₀ (κ → R₀)} {Y : Flow.Family → R₀}
    (hB : ∀ y, gram g.frame W.form (B y) = y) (hY : g.book.Printed W.form B g.frame Y)
    (h₂ : ∀ (v : Flow.Wide) i, constantCoeff (scaled g.frame Y v.val i) =
      g.frame.slice (table g.result) v.width i) :
    (∃ (r : ℕ) (b : Fin r → (Fin z.rank → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (b i) 0) ∧
      Letter.Stationary.Generates (fun i => complexSeries (Fin z.rank) (z.coordinates.drift i)) b) ∧
    ∃ c Z, Radial.Magnetic.Trace.TableData z.coordinates.drift
      (subst z.coordinates.inverse ∘ Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c Z := by
  obtain ⟨D,X,hd,hX,h₁,hreg,hD⟩ := hr
  have hF := Template.short_bare W z.neutral (f₀) hd hX hν hS hp hQ hΔ z.outer z.inner
    ha hs (l.first.template z.setup.orthonormalBasis).withPoint_rows hc hk he
  have hG := Template.short_bare W z.neutral g hB hY hν hS hp hQ hΔ z.outer z.inner
    ha hsp hpr hc (l := 1) one_pos (pow_one _).symm
  have hq : (1:ℝ)/3 ≤ 7/16 := by norm_num
  have hq' : (7:ℝ)/16 < 1/2 := by norm_num
  let f := (f₀)
  have h := f.room hq hq' hη
  let π := f.placement (7/16) hq
  obtain ⟨hm⟩ := f.aligned W z.neutral hd hX h π g hc hk he hu hη h₁ hF hG
  have hC := Flow.Joint.Change.transition_analytic f.result g.result h π
  refine ⟨matched_generators z.setup z.coordinates z.neutral f.result.solution g.result.solution
    hν hS hp hQ z.outer z.reciprocal hu hη hb hbu h₁ h₂ hC hm hD,?_⟩
  exact Flow.Grade.Gain.actual_cylinders z.setup z.coordinates z.neutral hν hS hp hQ z.outer
    z.reciprocal hm hη hv hbu h₁ h₂ hC hreg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
