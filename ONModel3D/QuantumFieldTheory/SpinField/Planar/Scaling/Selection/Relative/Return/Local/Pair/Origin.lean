module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Prepare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! At the origin the two inverse transfers are identities. This leaves
the ordinary correlation with the scalar dimensional rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap average)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_read)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d e : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    (z : Level s he d) (w : Level s he e)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v d) (EnergyIndex v e) B

local notation "τ" => residue a.drift M a.experiment.zero

theorem residue_eval (f : MvPowerSeries (Fin r) ℝ) :
    τ (a.eval M f) = constantCoeff f := by
  rw [StationaryCoordinates.eval, Letter.Period.atRoot_apply, residue_read,
    Letter.Period.subst_constant a.centered]

theorem inverse_origin : (inverse z a M).map τ = 1 := by
  ext i j
  change τ (a.eval M (correction z i j)) = _
  rw [residue_eval]
  exact congrFun (congrFun (correction_zero z) i) j

theorem normalize_origin (H : Table) :
    (normalize z w a M H).map τ = ((width m:ℝ)^(d+e)) • H.map τ := by
  rw [normalize_apply, Matrix.map_smul _ _ (map_smul τ _),
    Matrix.map_mul, Matrix.map_mul]
  change _ • (((inverse z a M).map τ)ᵀ * H.map τ * (inverse w a M).map τ) = _
  rw [inverse_origin, inverse_origin, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem power_origin (n : ℕ) (H : Table) :
    (((normalize z w a M)^n) H).map τ = (((width m:ℝ)^(d+e))^n) • H.map τ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_smul]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,normalize_origin,ih,← mul_smul,pow_succ']

theorem matrix_origin (u : Site) (i : EnergyIndex v d) (j : EnergyIndex v e) :
    τ (matrix z w a M u i j) =
      average v.fixed (times (term 0 (z.column i))
        (shiftMap v.fixed v.homogeneous u (term 0 (w.column j)))) := by
  rw [matrix,Matrix.of_apply,residue_eval,raw_apply,reading_origin,s.dynamics.law.initial,
    blend_term,Finsupp.antidiagonal_zero,Finset.sum_singleton,term_linear]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
