module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Definition

/-! A sampled magnetic window and its resampling give the same
reading on every sufficiently distant angular test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction
open Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Bond (width box_subset_ball Observable)
open Thermal.Bond.Single (vector)
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Infrared (pairing)
open Thermal.Infrared.Moving (pairer pairer_apply)
open Thermal.Infrared.Correlation (tick tick_unit)
open Thermal.Dose.Neutral.Replica (Square)
open Wall.Read (clock Far)
open Wall.Read.Word (ladder)
open Wall.Read.Word.Start (bounded raw pair_eq)
open Angular.Lattice (Angle DoubleAngle Probe)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u t : ℕ → ℕ} {d : ℝ} {p : Ultrafilter ℕ}

def coefficient (ν : Thermal.Bond.State) (u : ℕ → ℕ) (X : ℕ → Observable)
    (d : ℝ) (r : ℕ × ℕ) :=
  (tick r.1)^d * (DX ν (X r.2) (width 1 (u r.2)))⁻¹

def frame (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (u : ℕ → ℕ) (ht : ∀ i, 0 < t i) (d : ℝ) (r : ℕ × ℕ) : Angle :=
  coefficient ν u (fun i => bounded ν hS f (ht i)) d r •
    center ν (dipole (probeUnit ν S f) (reciprocal (t r.2) (ht r.2)) seed
      seed_windows.inner.admissible)

theorem frame_observable (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (u : ℕ → ℕ) (ht : ∀ i, 0 < t i) (d : ℝ) (r : ℕ × ℕ) :
    observable (frame ν hS f u ht d r) =
      coefficient ν u (fun i => bounded ν hS f (ht i)) d r • raw ν hS f (ht r.2) := by
  rw [frame,observable_smul,observable_center,observable_dipole hS]
  rfl

theorem frame_nonpos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : ∀ i, 0 < t i) (r : ℕ × ℕ) {B : DoubleAngle} (hB : Square B) :
    readPair ν (frame ν hS f u ht d r) B ≤ 0 :=
  nonpos hν _ _ seed_windows.inner.admissible
    (mul_nonneg (Real.rpow_nonneg (tick_unit _).1.le _) (inv_nonneg.mpr (norm_nonneg _))) hB

def evaluation (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (u : ℕ → ℕ) (ht : ∀ i, 0 < t i) (d : ℝ) (r : ℕ × ℕ) : Angle →L[ℝ] ℝ :=
  pairer ν (observable (frame ν hS f u ht d r))

private theorem compare_wall (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : ∀ i, 0 < t i) (r : ℕ × ℕ) (h₈ : 8 ≤ t r.2)
    (hsmall : 2*(t r.2:ℝ) < width ((clock r.1).val/8) (u r.2)) {Z : Angle}
    (hZ : Far (u r.2) (clock r.1) (observable Z)) :
    evaluation ν hS f u ht d r Z =
      (tick r.1)^d * Wall.Read.Word.Variable.response ν (u r.2) (bounded ν hS f (ht r.2)) (observable Z) := by
  have hOut : DependsOn (observable Z) (box (t r.2) : Set Site)ᶜ := by
    intro σ τ he
    exact hZ fun a ha => he a (fun hh => ha (box_subset_ball hsmall hh))
  rw [evaluation,pairer_apply,frame_observable,pairing]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [← pair_eq hν hS f (ht r.2) h₈ (observable Z) hOut]
  rw [Wall.Read.Word.Variable.response,Wall.Read.Word.Variable.original,real_inner_smul_left,
    real_inner_comm,vector,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,coefficient,mul_assoc]

theorem comparisons (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : ∀ i, 0 < t i) (hT : Tendsto t (p : Filter ℕ) atTop)
    (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*t i ≤ u i) :
    ∀ᶠ r in ladder p, ∀ Z : Angle, Far (u r.2) (clock r.1) (observable Z) →
      evaluation ν hS f u ht d r Z =
        (tick r.1)^d * Wall.Read.Word.Variable.response ν (u r.2) (bounded ν hS f (ht r.2)) (observable Z) := by
  apply eventually_curry_iff.mpr
  exact .of_forall fun j =>
    ((Wall.Dual.Variable.room hroom hT (div_pos (clock j).property (by norm_num))).and
      (hT.eventually_ge_atTop 8)).mono fun i hi Z hZ =>
      compare_wall hν hS ht (j,i) hi.2 hi.1.2 hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family
end
