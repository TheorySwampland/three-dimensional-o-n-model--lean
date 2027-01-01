module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence.Axis

/-! The original visit and one real generating family suffice for the long-table comparison. The recorded axis fixes both the lattice measurements and the initial values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter MeasureTheory Module Reference Letter Selection.Residue
open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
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

variable [Nonempty κ]

variable {Y : Flow.Family → MvPowerSeries (Fin z.rank) ℝ} {J : ℕ → ℝ}
    {z₀ : ℕ → Table.Map g.frame.Tone}

theorem Template.complete_axis (hS : IsRawField S) (hp : p ≠ 0) (hℓ : 0 < ℓ)
    (hc : ∀ z₀ : ℕ → Table.Map g.frame.Tone,
      Identify.Reads hν g.frame η.val (mesh s₀ ℓ) z₀ →
      (∀ Z : (Fin z.rank → ℝ) → Table.Map g.frame.Tone,
        AnalyticAt ℝ Z 0 → Z 0 = g.frame.slice (table g.result) θ.width →
        (∀ i, complexSeries (Fin z.rank) (scaled g.frame Y θ.val i) - scalar (fun y => Z y i) ∈
          forceIdeal (fun k => complexSeries (Fin z.rank) (z.coordinates.drift k))) →
        ∃ y ρ, Returns z.setup z.coordinates g.result.data η γ
          (g.frame.widen θ.val η.val ∘ Z ∘ z.setup.orthonormalBasis.toBasis.equivFunL)
          ν S p H β s₀ ℓ z₀ y ρ x) →
      HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q})
    (hr : Recorded hν S p l.R e (averaged sp.system sp.orthogonal e l.c)
      (averaged sp.system sp.orthogonal e d₀) l.A (width m ^ j) g.frame s₀ ℓ
      (Radial.Measured.cost x (Speed.cost H β s₀ ℓ) 1) J η.val z₀)
    (ha : ∀ Z : (Fin z.rank → ℝ) → Table.Map g.frame.Tone,
      AnalyticAt ℝ Z 0 → Z 0 = g.frame.slice (table g.result) θ.width →
      (∀ i, complexSeries (Fin z.rank) (scaled g.frame Y θ.val i) - scalar (fun y => Z y i) ∈
        forceIdeal (fun k => complexSeries (Fin z.rank) (z.coordinates.drift k))) →
      let _ := fixedEigen_finite v.system v.orthogonal 3
      let f := fun i => complexSeries (Fin z.rank) (z.coordinates.drift i)
      ∃ (k : ℕ) (b : Fin k → (Fin z.rank → ℝ) → ℝ),
        (∀ i, AnalyticAt ℝ (b i) 0) ∧ Letter.Stationary.Generates f b ∧
        ∃ y ρ, Nonempty (Renewal g.result.data η γ z.setup.orthonormalBasis.toBasis f
          (fun x i => b i (z.setup.orthonormalBasis.toBasis.equivFunL x))
          z.coordinates.detector.read v.K.push
          (g.frame.widen θ.val η.val ∘ Z ∘ z.setup.orthonormalBasis.toBasis.equivFunL)
          (Depth.visit ν S p Q s₀ ℓ) (Radial.Measured.cost x (Speed.cost H β s₀ ℓ) 1)
          z₀ y ρ x)) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  refine hc z₀ hr.2.1 ?_
  intro Z hZ hz he
  obtain ⟨k,b,hb,hi,y,ρ,hy⟩ := ha Z hZ hz he
  exact ⟨y,ρ,Returns.of_axis z.setup z.coordinates g.result.data hν hS hp hℓ hb hi hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
