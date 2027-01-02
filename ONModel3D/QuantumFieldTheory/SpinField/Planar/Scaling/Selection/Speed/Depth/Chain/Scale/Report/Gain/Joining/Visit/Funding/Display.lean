module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Witness

/-! Keep the chosen high table, its transport and all the geometric and cost bounds on the original physical period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

structure Display (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p₀ : RealTest)
    (sp : Spectrum Q Δ) {r : ℕ}
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3))
    (M w : ℕ) (L U C₀ : ℝ) where
  u : ℝ
  room : u ∈ Set.Ioo (1/3:ℝ) (1/2)
  d : ℝ
  height : (M:ℝ)+4 < d
  cutoff : ℝ
  cutoff_eq : cutoff = (M:ℝ)+4
  P : ℝ
  order : d < P
  [small : FiniteDimensional ℝ (low Q Δ cutoff)]
  [large : FiniteDimensional ℝ (low Q Δ P)]
  n : ℕ
  l : ℕ
  e : OrthonormalBasis (Fin n) ℝ (low Q Δ P)
  q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P)
  c : Fin n → Label (Mobius.Table.unit/4) (Mobius.Table.unit/2) →₀ ℝ
  free : Experiment.Price.freeBook sp e c
  j : ℕ
  long : 6 ≤ j
  v : Fin n → Mobius.Table.Outside →₀ ℝ
  t : Grade.Template sp e q y (Mobius.Table.unit/4) (Mobius.Table.unit/2) L (3^w) j c v
    ((((3^w:ℕ):ℝ)^j)^d / (((3^w:ℕ):ℝ)^j)^3)
  fit : Fit {t.frame with protect := U}
  margins : Room.Margins {t.frame with protect := U} t.tuning
  points : t.PointRows
  spacious : t.spacious
  X : Supply (Fin n) Q Δ cutoff d u ⟨0,le_rfl,zero_le_one⟩
  J : Transport t.result.valid t.result.bound t.gain X
  cost : X.F.cost = max C₀ (t.gain.a * t.frame.cost)
  period : X.F.period = (width (tri w):ℝ)
  length : X.F.long = j
  protect : X.F.protect = L
  raised : Fit {X.F with protect := U}
  ends : X.F.ends = t.book.ends
  invariant : Flow.Mark.Orbit.Invariant t.book ℝ
  unit : ∃ k, X.F.ends.unit.val = (scale X.F k).val
  tuning : X.N = {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum}
  prepared : Shield.Spectator.Free.Prepared hν S p₀ X
  intertwined : Experiment.Price.Intertwined sp e X
  embedded : Experiment.Price.Embedded sp X
  base : BaseTest X

attribute [instance] Display.small Display.large

variable (D : Display hν S p₀ sp y M w L U C₀)

theorem Display.enough : D.t.gain.a * D.t.frame.cost ≤ D.X.F.cost :=
  (le_max_right ..).trans_eq D.cost.symm

theorem Display.funded : C₀ ≤ D.X.F.cost := (le_max_left ..).trans_eq D.cost.symm

theorem Display.ternary : D.X.F.period = ((3^w:ℕ):ℝ) := by rw [D.period,width_tri]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
