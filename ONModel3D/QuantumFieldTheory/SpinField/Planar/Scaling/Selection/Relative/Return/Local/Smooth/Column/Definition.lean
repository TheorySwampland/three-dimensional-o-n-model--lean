module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Normalize

/-! A true formal inverse normalizes the columns coherently at every
depth and for every evaluation of the stationary coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Frame

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Module MvPowerSeries Finset
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} (z : Frame s T d)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => Band.EnergyIndex v T d
local notation "b" => ((width m:ℝ)^d)

def unipotent : Matrix I I R := 1 + z.increment

theorem unipotent_zero : constantCoeff.mapMatrix z.unipotent = 1 := by
  rw [unipotent, map_add, map_one]
  have h : constantCoeff.mapMatrix z.increment = 0 := by
    ext i j
    exact z.zero i j
  rw [h, add_zero]

def correction : Matrix I I R := (inverse_of_constant z.unipotent_zero).choose

theorem correction_mul : z.correction * z.unipotent = 1 :=
  (inverse_of_constant z.unipotent_zero).choose_spec.1

theorem mul_correction : z.unipotent * z.correction = 1 :=
  (inverse_of_constant z.unipotent_zero).choose_spec.2.1

theorem correction_zero : constantCoeff.mapMatrix z.correction = 1 :=
  (inverse_of_constant z.unipotent_zero).choose_spec.2.2

theorem correction_ofLow {he : Low.Outer v} (w : Local.Level s he d) :
    (Band.ofLow w).correction = Pair.correction w := rfl

def synth : (I → R) →ₗ[R] Test :=
  ∑ i, (LinearMap.proj i).smulRight (z.column i)

theorem synth_apply (u : I → R) : z.synth u = ∑ i, u i • z.column i := by
  rw [synth, LinearMap.sum_apply]
  rfl

private theorem unipotent_column (j : I) :
    rescale s d (z.column j) = ∑ i, z.unipotent i j • z.column i := by
  rw [z.motion]
  have h (i : I) : z.unipotent i j • z.column i =
      (if i = j then z.column i else 0) + z.increment i j • z.column i := by
    rw [unipotent, Matrix.add_apply, Matrix.one_apply]
    refine (add_smul (if i = j then (1:R) else 0) (z.increment i j) (z.column i)).trans ?_
    by_cases h : i = j <;> simp only [h, ite_true, ite_false, one_smul, zero_smul]
  simp [h, sum_add_distrib]

theorem rescale_synth (u : I → R) :
    rescale s d (z.synth u) = z.synth (z.unipotent.mulVec u) := by
  rw [synth_apply, synth_apply, map_sum]
  simp only [map_smul, unipotent_column, smul_sum, Matrix.mulVec, dotProduct]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j, (z.unipotent i j * u j) • z.column i := by
      refine sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm]
    _ = _ := Finset.sum_smul.symm

def normalized (n : ℕ) (u : I → R) : Test :=
  (C (b^n) : R) • z.synth ((z.correction^n).mulVec u)

theorem normalized_zero (u : I → R) : z.normalized 0 u = z.synth u := by
  simp [normalized]

theorem normalized_step (n : ℕ) (u : I → R) :
    posterior s (z.normalized (n+1) u) = z.normalized n u := by
  calc
    _ = (C (b^n) : R) • rescale s d (z.synth ((z.correction^(n+1)).mulVec u)) := by
      rw [normalized, map_smul, pow_succ, map_mul, rescale, LinearMap.smul_apply, smul_smul]
    _ = _ := by
      rw [rescale_synth, Matrix.mulVec_mulVec, pow_succ', ← mul_assoc,
        mul_correction, one_mul, normalized]

theorem normalized_above {V : ℝ} (W : Spectrum s V)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M n : ℕ) (u : I → R) : W.Above a M d (z.normalized n u) := by
  intro e he i
  rw [normalized, synth_apply, Spectrum.entry, map_smul, map_sum]
  simp only [smul_eq_mul, map_mul, map_sum, map_smul]
  have hz (j : I) : a.eval M ((W.dual e).row i (z.column j)) = 0 :=
    W.above_column a M z j e he i
  simp only [hz, mul_zero, sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Frame
end
