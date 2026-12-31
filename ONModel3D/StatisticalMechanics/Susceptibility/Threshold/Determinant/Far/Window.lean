module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Signal
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.History
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Trial

/-! The far detector is one positive dipole in a fixed orientation.
Its physical mesh is four times the radius of the last exterior
prediction. The two separated legs avoid both the ball and the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far

open Filter PhaseDiagram Synchronous Projection
open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling Thermal
open Bond (ball width)
open Infrared.Correlation (outer windows)
open Uniqueness.Rank.Radial.Wall.Read.Word.Start (responseWindow response_depends)

variable {S : LatticeFamily} {s : ℕ} (ν : State) (hS : IsRawField S) (f : RealTest)
    (hs : 0 < s)

def window : Reading :=
  Infrared.sample hS (probeUnit ν S f) (reciprocal s hs) outer

theorem positive : Positive (window ν hS f hs) :=
  (Small.sample_test hS _ _ windows.outer.admissible).positive

theorem scalar : Unit.Scalar (window ν hS f hs) :=
  Orbit.sample_frame hS _ _ windows.outer.admissible

private theorem response : responseWindow ν hS f 0 hs 0 = window ν hS f hs := by
  simp only [responseWindow,pow_zero,Real.one_rpow,Orbit.at_one,one_smul,window]

theorem exterior :
    DependsOn (window ν hS f hs) (ball (width 1 s) : Set Site)ᶜ := by
  have h := Orbit.response_exterior ν hS f 0 hs 0
  rw [response,pow_zero,one_mul] at h
  apply h.mono
  refine Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Bond.ball_mono ?_))
  rw [width,one_mul]
  exact div_le_self (Nat.cast_nonneg _) (by norm_num)

theorem outside {r : ℕ} (hr : r ≤ s) :
    DependsOn (window ν hS f hs) (box r : Set Site)ᶜ := by
  rw [← response]
  apply response_depends hS hs
  intro x hx
  rw [pow_zero,one_mul]
  exact (mem_box_norm.mp hx).trans (Nat.cast_le.mpr hr)

theorem outside_dyadic (N J : ℕ → ℕ) (i : ℕ) (hi : 0 < mesh N J i) :
    DependsOn (window ν hS f hi) (box (2 * 2^(J i) * N i) : Set Site)ᶜ :=
  outside _ _ _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far
end
