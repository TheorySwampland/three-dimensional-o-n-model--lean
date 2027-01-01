module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Supply
import Mathlib.Tactic.NormNum

/-! Keep the endpoint cost of the chosen trial when changing the marked grading. -/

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


open High.Reprice (Range Transport)
open NonGaussian

variable (f : Template s e u y R A b j (averaged s.system s.orthogonal e c) (averaged s.system s.orthogonal e d))

variable {f} {μ θ : Flow.Wide} (z : Coating (Q := Q) (Δ := Δ) (R := R) (s := s) (e := e) (u := u) (y := y) (A := A) (b := b) (j := j) (c := c) (d := d) f μ θ)

theorem Coating.supplied_cost [FiniteDimensional ℝ (low Q Δ 3)] {a : ℝ} {η : Flow.Wide}
    (hu : 1/3 ≤ a) (hu' : a < 1/2) (hη : η.val ≤ 1/10) :
    ∃ Y : High.Supply κ Q Δ 3 z.exponent a η,
      Nonempty (Transport z.template.result.valid z.template.result.bound z.template.gain Y) ∧
      Y.F.cost = z.gain.a * f.frame.cost ∧
      Y.N = {z.template.tuning with normal := z.template.result.normal, vacuum := z.template.result.vacuum} :=
  z.template.supplied_cost (by norm_num) z.exponent_eq z.budget z.range (by norm_num) hu hu' hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
