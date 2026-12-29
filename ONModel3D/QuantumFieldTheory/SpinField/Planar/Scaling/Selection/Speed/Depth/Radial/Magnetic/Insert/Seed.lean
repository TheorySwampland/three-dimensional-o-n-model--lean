module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Detector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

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

open UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)

variable {M : ℕ}

/-- The order-zero value of a test is unchanged by either the
detector inverse or the passage to separated jets. -/
theorem residue (M : ℕ) (p : MvPowerSeries (Fin r) ℝ) :
    Separated.residue a.experiment.zero (specialize s a M p) = constantCoeff p := by
  rw [specialize,AlgHom.comp_apply,Separated.residue_project,StationaryCoordinates.eval,
    atRoot_apply,residue_read,Letter.Period.subst_constant a.centered]

def seed (x : Row v r) : ℝ := constantCoeff (expectation s x)

theorem seed_zero (x : Row v r) :
    seed s x = Meet.Restart.Layer.average v.fixed (term 0 x) := by
  simp only [seed,expectation,← coeff_zero_eq_constantCoeff_apply,Center.reading,
    value_coeff,Finsupp.antidiagonal_zero,Finset.sum_singleton,s.dynamics.law.initial]

/-- The period test uses these entries at every finite
order. Multiplication is taken in the original parameter ring. -/
def matrixRead (L : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)) (i j : Fin r) :
    Row v r :=
  L i j • (embed (unitTest v.estimates) : Row v r)

theorem matrixRead_value (L : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ))
    (i j : Fin r) :
    expectation s (matrixRead L i j) = L i j := by
  rw [matrixRead,map_smul,expectation,s.dynamics.law.normalized,smul_eq_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
