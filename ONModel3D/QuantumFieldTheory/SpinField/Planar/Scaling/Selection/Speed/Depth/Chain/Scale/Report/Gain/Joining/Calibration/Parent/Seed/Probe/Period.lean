module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.GradedRead

/-! Use the actual graded matrix and boundary of a frame whose period divides the observed lattice scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram Book)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (w : Fields a α)
    {P a₀ a₁ price q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {β j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label a₀ a₁ →₀ ℝ} {d : κ → Outside →₀ ℝ}

open Letter.Period (Neutral)
open Flow.Joint.Change (array realArray localColumn transition)
open Flow.Slot (table)
open Letter.Period.Magnetic.Germ (sample)
open scoped Matrix

open Flow.Mark (Book view Trace observe)
open Eliminate (averaged)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable (n : Neutral s)
    (f : Flow.Grade.Template σ e u y a₀ a₁ q β j c d price)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame w.form (D z) = z) (hX : f.book.Printed w.form D f.frame X)
    {η : Flow.Wide} (h : Flow.Slot.Room f.frame (1/3) η (f.frame.ratio.val^3))
    (p : Flow.Slot.Placement f.frame (1/3))

local notation "S₀" => Flow.Grade.Fixed.spread σ e u
local notation "P₀" => Flow.Grade.Fixed.fold σ e u

set_option maxRecDepth 4096
open Letter.Period.Magnetic.Insertion.Physical (Boundary Recorded read_chart)

def period_boundary (hr : f.PointRows) :
    Boundary Q Δ f.frame {f.tuning with normal := f.result.normal, vacuum := f.result.vacuum}
      (Flow.reference (Equator.Rigid.normalizedKernel Q) Δ
        (Mobius.Table.Power.Annular.kit e (averaged σ.system σ.orthogonal e c)
          (averaged σ.system σ.orthogonal e d)) f.frame.protect f.frame.ratio.val) f.book :=
  ⟨rfl,σ,P,e,⟨c,rfl⟩,⟨d,rfl⟩,hr,f.result.valid,f.result.control,rfl⟩

def period_basis (M : ℕ) (f : Flow.Grade.Template σ e u y a₀ a₁ q β j c d price) :
    Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M) :=
  Short.Cubic.basis (J := Letter.Period.Separated.Quotient a.drift M)
    M w (Letter.Period.Separated.project a.drift M)
    (realArray a.drift M (Flow.Grade.Fixed.fold σ e u))
    (realArray a.drift M f.result.data.project) n f.frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
