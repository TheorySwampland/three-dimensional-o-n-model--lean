module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Template
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Keep the priced table and the transported chart when
the energy-three basis is selected later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Eliminate (low Label averaged realize)
open Mobius.Table (Outside)
open Mobius.Table.Annular (kit)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Report.Gain.Joining.Spherical.Height (Lift)
open Report.Gain.Joining.Calibration
open Equator.Rigid (normalizedKernel)
open Flow.Slot (table)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

open NonGaussian
open High.Reprice (Transport)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν}
    (l : Layout hν S p s e u) {μ θ : Flow.Wide}
    (z : Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ)
    {r' : ℕ}

def Layout.recoat (y' : OrthonormalBasis (Fin r') ℝ (fixedEigen s.system s.orthogonal 3)) :
    Coating (c := l.c) (d := l.d) (l.first.template y').withPoint μ θ :=
  ⟨z.exponent,z.price,z.inner,z.outer,z.paid,z.gain,z.eq,z.wide,z.exponent_eq,z.budget,z.range⟩

variable [FiniteDimensional ℝ (low Q Δ 3)] {a : ℝ} {η : Flow.Wide}
    {X : High.Supply κ Q Δ 3 z.exponent a η}
    (J : Transport z.template.result.valid z.template.result.bound z.template.gain X)

def Layout.transfer (y' : OrthonormalBasis (Fin r') ℝ (fixedEigen s.system s.orthogonal 3)) :
    let t := (l.recoat z y').template
    Transport t.result.valid t.result.bound t.gain X :=
  ⟨J.move,J.initial,J.read,J.period,J.long,J.protect,J.ends,J.price⟩

theorem Layout.coating_supply (hl : l.Projected) (hw : μ.val < θ.val)
    (hu : 1/3 ≤ a) (hu' : a < 1/2) (hη : η.val ≤ 1/10) :
    ∃ (r : ℕ) (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
      (z : Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ)
      (X : High.Supply κ Q Δ 3 z.exponent a η),
      Nonempty (Transport z.template.result.valid z.template.result.bound z.template.gain X) := by
  have := Letter.Packet.Field.Annulus.Symmetry.fixedEigen_finite s.system s.orthogonal 3
  let y' := stdOrthonormalBasis ℝ (fixedEigen s.system s.orthogonal 3)
  obtain ⟨t⟩ := hl.coating y' hw
  obtain ⟨Y,hY⟩ := t.supplied hu hu' hη
  exact ⟨_,y',t,Y,hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
