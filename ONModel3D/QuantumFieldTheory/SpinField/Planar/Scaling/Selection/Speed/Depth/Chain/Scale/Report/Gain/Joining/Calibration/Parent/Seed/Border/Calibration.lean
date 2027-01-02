module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Contravariant

/-! Both rows of the actual tuning are read by the canonical adjoint detector. The vacuum has a single fixed coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)


open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd
open Network.Eliminate (averaged realize_turn)
open Experiment.Price (rotate coordinate_read)
open ContinuousLinearMap (adjoint)
open Letter.Packet.Field.Annulus.Symmetry (action)
open Uniqueness.Rank.Radial.Wall.Read (space)

local notation "I₀" => Network.Eliminate.realize e (averaged sp.system sp.orthogonal e d₀) Q Δ
local notation "G₀" => Coordinate.read e (adjoint (I₀))

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem read_turn (g : Group3) (v : space Q Δ) :
    Experiment.Price.rotate sp e g ((G₀) v) = (G₀) (action sp.system sp.orthogonal g v) :=
  (coordinate_read sp e (T := I₀) (fun g x => realize_turn sp.system sp.orthogonal e d₀ g x) g v).symm

theorem normal (h : t.PointRows) (g : Group3) :
    Covariant (Experiment.Price.rotate sp e g) g.2.perm g.2.sign t.result.normal := by
  intro c
  unfold Grade.Template.PointRows at h
  rw [h]
  change Experiment.Price.rotate sp e g ((G₀) (Magnet.state (normalizedKernel Q) Δ c)) =
    g.2.sign c • (G₀) (Magnet.state (normalizedKernel Q) Δ (g.2.perm c))
  rw [read_turn (sp := sp) (e := e) (d₀ := d₀),center sp,map_smul]

theorem vacuum (h : t.VacuumRow) (g : Group3) :
    Covariant (Experiment.Price.rotate sp e g) (Equiv.refl (Fin 1)) (fun _ => 1)
      (fun _ => t.result.vacuum) := by
  intro c
  unfold Grade.Template.VacuumRow at h
  rw [h]
  change Experiment.Price.rotate sp e g ((G₀) (Mobius.Table.state (normalizedKernel Q) Δ 1)) =
    (1:ℝ) • (G₀) (Mobius.Table.state (normalizedKernel Q) Δ 1)
  rw [read_turn (sp := sp) (e := e) (d₀ := d₀),empty sp,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
