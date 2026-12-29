module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Matrix
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! One inverse action normalizes both energy labels. The inverse
is taken in the full formal ring before restricting to the stationary
algebra, so the same labels are used on all jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d e : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    (z : Level s he d) (w : Level s he e)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v d) (EnergyIndex v e) B

def correction := (inverse_of_constant (unipotent_zero z)).choose

theorem correction_zero : constantCoeff.mapMatrix (correction z) = 1 :=
  (inverse_of_constant (unipotent_zero z)).choose_spec.2.2

def inverse := (a.eval M).toRingHom.mapMatrix (correction z)

theorem transfer_inverse : transfer z a M * inverse z a M = 1 := by
  rw [transfer,inverse,← map_mul]
  have h : unipotent z * correction z = 1 :=
    (inverse_of_constant (unipotent_zero z)).choose_spec.2.1
  rw [h,map_one]

theorem inverse_transfer : inverse z a M * transfer z a M = 1 := by
  rw [transfer,inverse,← map_mul]
  have h : correction z * unipotent z = 1 :=
    (inverse_of_constant (unipotent_zero z)).choose_spec.1
  rw [h,map_one]

def normalize : Module.End ℝ Table :=
  ((width m:ℝ)^(d+e)) •
    (mulRightLinearMap (EnergyIndex v d) ℝ (inverse w a M)).comp
      (mulLeftLinearMap (EnergyIndex v e) ℝ (inverse z a M)ᵀ)

theorem normalize_apply (H : Table) :
    normalize z w a M H = ((width m:ℝ)^(d+e)) •
      ((inverse z a M)ᵀ * H * inverse w a M) := rfl

theorem normalize_step (u : Site) :
    normalize z w a M
      (matrix z w a M (width m • u) - error z w a M (width m • u)) =
      matrix z w a M u := by
  rw [normalize_apply,← Matrix.smul_mul,← Matrix.mul_smul,matrix_step,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.transpose_mul,transfer_inverse,
    Matrix.transpose_one,Matrix.one_mul,Matrix.mul_assoc,transfer_inverse,Matrix.mul_one]

def atDepth (u : Site) (n : ℕ) : Table :=
  ((normalize z w a M)^n) (matrix z w a M ((width m)^n • u))

theorem increment (u : Site) (n : ℕ) :
    atDepth z w a M u (n+1) - atDepth z w a M u n =
      ((normalize z w a M)^(n+1)) (error z w a M ((width m)^(n+1) • u)) := by
  let x := (width m)^n • u
  have h := normalize_step z w a M x
  rw [map_sub] at h
  rw [atDepth,atDepth,pow_succ (normalize z w a M),pow_succ' (width m),
    mul_apply_eq_comp,mul_apply_eq_comp,mul_smul,← map_sub]
  exact congrArg ((normalize z w a M)^n) (sub_eq_iff_eq_add.mpr
    ((sub_eq_iff_eq_add.mp h).trans (add_comm ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
