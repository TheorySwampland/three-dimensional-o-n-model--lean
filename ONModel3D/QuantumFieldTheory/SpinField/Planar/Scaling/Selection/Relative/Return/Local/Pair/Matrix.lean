module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Matrix

/-! Simultaneous block rescaling of two energy frames. The matrices
act on the two labels before evaluating the bilinear reading. -/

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
local notation "R" => MvPowerSeries (Fin r) ℝ

def unipotent : Matrix (EnergyIndex v d) (EnergyIndex v d) R := 1 + z.increment

theorem unipotent_zero : constantCoeff.mapMatrix (unipotent z) = 1 := by
  rw [unipotent,map_add,map_one]
  have h : constantCoeff.mapMatrix z.increment = 0 := by
    ext i j
    exact z.zero i j
  rw [h,add_zero]

theorem motion (j : EnergyIndex v d) :
    rescale s d (z.column j) = ∑ i, unipotent z i j • z.column i := by
  rw [z.motion]
  have h (i : EnergyIndex v d) :
      unipotent z i j • z.column i =
        (if i = j then z.column i else 0) + z.increment i j • z.column i := by
    rw [unipotent,Matrix.add_apply,Matrix.one_apply]
    refine (add_smul (if i = j then (1:R) else 0) (z.increment i j) (z.column i)).trans ?_
    by_cases h : i = j <;> simp only [h,ite_true,ite_false,one_smul,zero_smul]
  simp [h,sum_add_distrib]

def transfer := (a.eval M).toRingHom.mapMatrix (unipotent z)

def matrix (u : Site) : Matrix (EnergyIndex v d) (EnergyIndex v e) B :=
  Matrix.of fun i j => a.eval M (raw s u (z.column i) (w.column j))

def error (u : Site) : Matrix (EnergyIndex v d) (EnergyIndex v e) B :=
  Matrix.of fun i j => a.eval M
    (reading s.dynamics.Q (splitError s (z.column i) (w.column j) u))

theorem matrix_step (u : Site) :
    ((width m:ℝ)^(d+e)) •
      (matrix z w a M (width m • u) - error z w a M (width m • u)) =
    (transfer z a M)ᵀ * matrix z w a M u * transfer w a M := by
  ext i j
  rw [Matrix.smul_apply,Matrix.sub_apply,matrix,error,Matrix.of_apply,Matrix.of_apply,
    scaled_step,motion,motion,map_sum (raw s u),LinearMap.sum_apply,map_sum]
  simp only [map_smul (raw s u),LinearMap.smul_apply,smul_eq_mul,map_mul,map_sum,map_smul,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  change a.eval M (unipotent w k j) * (a.eval M (unipotent z l i) *
      a.eval M (raw s u (z.column l) (w.column k))) =
    a.eval M (unipotent z l i) * a.eval M (raw s u (z.column l) (w.column k)) *
      a.eval M (unipotent w k j)
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
