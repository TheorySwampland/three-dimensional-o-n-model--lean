module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Admit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Enter

/-! Keep one formal power series for every order of the return test.
The inverse and canonical printing are evaluated on the selected long frame. -/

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

variable [Nonempty κ]

def Template.Comparison (η θ : Flow.Wide) (γ : ℝ) (H : ℝ → ℝ) (β s₀ ℓ : ℝ)
    (x : ℕ → Modes v) (Y : Flow.Family → MvPowerSeries (Fin z.rank) ℝ) : Prop :=
  ∀ z₀ : ℕ → Table.Map g.frame.Tone,
    Identify.Reads hν g.frame η.val (mesh s₀ ℓ) z₀ →
    (∀ Z : (Fin z.rank → ℝ) → Table.Map g.frame.Tone,
      AnalyticAt ℝ Z 0 → Z 0 = g.frame.slice (table g.result) θ.width →
      (∀ i, complexSeries (Fin z.rank) (scaled g.frame Y θ.val i) - scalar (fun y => Z y i) ∈
        forceIdeal (fun k => complexSeries (Fin z.rank) (z.coordinates.drift k))) →
      ∃ y ρ, Returns z.setup z.coordinates g.result.data η γ
        (g.frame.widen θ.val η.val ∘ Z ∘ z.setup.orthonormalBasis.toBasis.equivFunL)
        ν S p H β s₀ ℓ z₀ y ρ x) →
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q}

omit [Nonempty κ] in
theorem Template.long_print :
    ∃ (B : Module.End R₀ (κ → R₀)) (Y : Flow.Family → R₀),
      (∀ y, gram g.frame W.form (B y) = y) ∧ Y = Print.canonical g.book g.frame W.form B ∧
      g.book.Printed W.form B g.frame Y ∧
      ∀ (v : Flow.Wide) i, constantCoeff (scaled g.frame Y v.val i) =
        g.frame.slice (table g.result) v.width i := by
  obtain ⟨B,hd,hr⟩ := W.formal_inverse g.result.valid g.result.control.dual'
  have hp := Print.canonical_printed g.book g.frame W.form B
  exact ⟨B,_,hd,rfl,hp,W.slice g.result.valid g.book_ends hr g.result.solution.steady hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
