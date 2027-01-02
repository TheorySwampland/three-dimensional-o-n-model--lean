module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Replay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Guard.Agreement

/-! Recover the strong printed table on the original common magnetic inverse, including its exact high gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Critical
open Network.Eliminate (low Label averaged realize)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Equator.Rigid (normalizedKernel)
open Spherical.Moment (Exchangeable)
open Calibration.Parent.Seed.Orbit (entry_bound)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ} {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {a b L : ℝ} {β j : ℕ} {c : κ → Label a b →₀ ℝ}
    {v : κ → Mobius.Table.Outside →₀ ℝ} {price : ℝ}
    (t : Grade.Template sp e q y a b L β j c v price)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Plane (zeroSample cold matrix)
open Calibration.High (Supply)
open Experiment.Price (real_printed real_invariant)

variable {p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {θ : Wide}
    (X : Supply κ Q Δ p d u θ)

local notation "A₀" => Grade.law (normalizedKernel Q) Δ

theorem common_inverse (he : X.F.ends = t.frame.ends) :
    (matrix t).toLinearMap = X.m.D.toLinearMap := by
  have hi : Function.Injective (Mark.gram t.frame A₀) :=
    LinearMap.injective_iff_surjective.mpr fun v => ⟨matrix t v,Plane.right t v⟩
  apply LinearMap.ext
  intro x
  apply hi
  change Mark.gram t.frame A₀ (matrix t x) = Mark.gram t.frame A₀ (X.m.D x)
  rw [Plane.right,← Grade.Raw.gram_ends he]
  exact ((Grade.law_agrees _ _).real_dual X.valid X.m.control.dual' x).symm

theorem actual (he : X.F.ends = t.frame.ends) (hg : X.m.a = t.gain.a) (hd : 3 ≤ d) :
    Reads (zeroSample t cold) θ X.o := by
  have he' := he.trans t.book_ends
  refine ⟨X.valid.fit,real_invariant sp e X t he' hd,fun w hw => ?_⟩
  change Flow.value X.F.cost X.F.period_pos X.o θ.width w =
    t.gain.a^Network.Flow.count w.2 * A₀ (t.book.state A₀ (matrix t).toLinearMap X.F w)
  rw [X.stable θ,Calibration.High.weight,hg,common_inverse t X he]
  exact congrArg (t.gain.a^Network.Flow.count w.2 * ·)
    (t.book.state_eq _ _ (real_printed sp e X t he') hw.1 hw.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
