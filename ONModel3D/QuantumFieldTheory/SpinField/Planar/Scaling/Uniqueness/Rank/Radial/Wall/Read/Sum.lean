module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Vacuum

/-! Realize a finite combination of smoothed magnetic words on a lattice.
Zero legs give the actual vacuum and the centered bond has exactly
zero response there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Thermal.Infrared.Correlation (tick tick_unit)
open Equator.Rigid (Measured Growth normalized_regular)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Thermal.Dose.Leg (Geometry)

open Thermal.Bond (Observable)
open Stress.Shear.Net.Window (Atom empty_valid empty_radial interior_of_valid)
open Thermal.Dose.Neutral.Dipole (vacuum)

def sample (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) (Q : FieldLaw 2)
    (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n) : Test →ₗ[ℝ] Observable :=
  Finsupp.linearCombination ℝ (fun a : Atom => observation ν hS f Q Δ s a hn)

theorem sample_far (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n) (A : Test) :
    Far n s (sample ν hS f Q Δ s hn A) := by
  intro σ τ h
  simp only [sample,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (A a • ·) (observation_far ν hS f Q Δ s a hn h)

def functional (ν : Thermal.Bond.State) (n : ℕ) : Observable →ₗ[ℝ] ℝ :=
  (innerSL ℝ (original ν n)).toLinearMap.comp
    (ContinuousMap.toLp 2 ν.toMeasure ℝ).toLinearMap

theorem response_sub (ν : Thermal.Bond.State) (n : ℕ) (X Y : Observable) :
    response ν n (X-Y) = response ν n X - response ν n Y :=
  map_sub (functional ν n) X Y

theorem sample_measure (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n) (A : Test) :
    response ν n (sample ν hS f Q Δ s hn A) = measure ν hS f Q Δ s hn A := by
  change functional ν n (sample ν hS f Q Δ s hn A) = _
  simp only [sample,measure,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  rfl

def empty : Atom := ⟨_,interior_of_valid empty_valid⟩

def constant : Test := Finsupp.single empty 1

theorem vectorize_constant (hg : Geometry (normalizedKernel Q) Δ) :
    vectorize Q Δ constant = vacuum (normalizedKernel Q) Δ := by
  rw [vectorize,constant,Finsupp.linearCombination_single,one_smul]
  exact empty_radial hg.conformal

theorem measure_constant (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n) :
    measure ν hS f Q Δ s hn constant = 0 := by
  have he (σ) : observation ν hS f Q Δ s empty hn σ = 1 := by
    let a := reciprocal n hn
    let ω := (probeUnit ν S f a).val • S a σ
    let R := specimen Q Δ s empty
    exact Fintype.prod_empty (fun i : Fin 0 => gain Q *
      ω (componentTest (N := 2) (R.color i) (R.test i)))
  rw [measure,constant,Finsupp.linearCombination_single,one_smul,response_eq]
  simp only [he,mul_one,Thermal.Bond.integral_U,mul_zero]

theorem vacuum_test (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i)
    (hg : Geometry (normalizedKernel Q) (dimension f Q)) :
    ∃ A, vectorize Q (dimension f Q) A = vacuum (normalizedKernel Q) (dimension f Q) ∧
      ∀ j, Tendsto (fun i => form ν hS f Q hu j i A) atTop (𝓝 0) :=
  ⟨constant,vectorize_constant hg,fun j => tendsto_const_nhds.congr fun i =>
    (measure_constant ν hS f Q _ (clock j) (hu i)).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
