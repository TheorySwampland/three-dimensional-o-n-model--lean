module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Calibrate

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter Letter.Period Letter.Packet.Field Module MvPowerSeries Measured
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

open Letter.Period.Metric (feedback zeroMap)

variable (B : Row v r → Fin r → Row v r)
    (U : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ))

/-- Transport the full formal period increment in the same detector
basis, before specializing to a branch or a truncation order. -/
def periodRow (i j : Fin r) : Row v r :=
  matrixRead (matrix s a B * U * (matrix s a B)⁻¹) i j

def mark : Terminal.Observation (Fin r) (Fin r × List (Fin r)) :=
  Mark.observe (direction s a B) (seed s) (periodRow s a B U)

variable {B}

theorem ordinary (h : differentiates s a B) (M : ℕ) :
    (basis s a h M).val.map (zeroMap a.experiment.zero) = 1 := by
  refine Eq.trans ?_ (initial s a h)
  ext i j
  exact residue s a M (matrix s a B i j)

theorem transported (h : differentiates s a B) (M : ℕ) (i j : Fin r) :
    feedback (basis s a h M) (a.measured M U) i j =
      finite s a M (periodRow s a B U i j) := by
  let φ : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ) →+*
      Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M) :=
    (specialize s a M).toRingHom.mapMatrix
  have hmat : feedback (basis s a h M) (a.measured M U) =
      φ (matrix s a B * U * (matrix s a B)⁻¹) := by
    rw [map_mul,map_mul]
    rfl
  rw [hmat,finite,periodRow,matrixRead_value]
  rfl

def periodTest (h : differentiates s a B) (M : ℕ)
    (hP : a.marker M * Separated.differential a.drift M = a.measured M U * a.marker M)
    {H : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M)}
    (hH : Hᵀ = H) (hU : H * a.measured M U = (a.measured M U)ᵀ * H) :
    Period.Test a.drift (mark s a B U) a.experiment.zero
      (H.map (zeroMap a.experiment.zero)) M :=
  Mark.test (direction s a B) (seed s) (periodRow s a B U) (finite s a M)
    (A := basis s a h M) (K := a.marker M) (U := a.measured M U)
    (B := B) (x := coordinate s a) (H := H)
    (coordinate_specialize s a M) (entry s a h M) (split s a h M)
    (fun x => residue s a M (expectation s x)) (ordinary s a h M) (a.marker_normal M)
    hP (transported s a U h M) hH hU (fun _ hn ψ x => along s a h hn ψ x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
