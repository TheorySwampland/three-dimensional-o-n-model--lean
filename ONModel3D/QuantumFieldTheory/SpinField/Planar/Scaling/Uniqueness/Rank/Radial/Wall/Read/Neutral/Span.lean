module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Tensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate

/-! # Neutral states from the invariant point readings

In the realized radial family an invariant vector is separated by
invariant preparations. Their normalized expansions coincide with
the contractions generating the closed neutral subspace. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Symmetry

open Critical MeasureTheory
open NonGaussian (betaChi)
open Thermal.Dose.Leg.Insert (neutral contracted)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Word vector Space)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}

private theorem from_family {Δ : ↥(clusterLaws ν S f) → ℝ}
    {σ : ↥(clusterLaws ν S f) → Thermal.Crossing.Spectrum}
    (d : ∀ y : ↥(clusterLaws ν S f), Thermal.Bond.Radial y.val (Δ y) (σ y))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (y : ↥(clusterLaws ν S f)) :
    ∀ x : Space (magneticExtension (d y).K) (Δ y),
      (∀ a : Word, Spin.Invariant (fun i =>
        ⟪x,vector (magneticExtension (d y).K) (Δ y) (Spin.recolor a i)⟫_ℝ)) →
      x ∈ neutral (d y).K (Δ y) := by
  have hsep : Projection.Separates (Spin.fixed d y) (Spin.prepare d y) :=
    fun _ hv => Spin.separated d y hv
  have he := hsep.closed_span (Spin.fixed_closed d y) (Spin.prepare_mem d hν hS hf y)
  have heq : Spin.prepare d y = contracted (d y).K (Δ y) := by
    funext t
    rw [Spin.prepare_eq]
    rfl
  rw [heq] at he
  intro x hx
  unfold neutral
  rw [he]
  intro a
  apply (congrArg Spin.Invariant (show Spin.read d y x a = fun i =>
    ⟪x,vector (magneticExtension (d y).K) (Δ y) (Spin.recolor a i)⟫_ℝ from
      funext fun _ => real_inner_comm ..)).mpr (hx a)

theorem neutral_of_spin {x : space Q (dimension f Q)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hx : ∀ a : Word, Spin.Invariant (fun i =>
      ⟪x,vector (magneticExtension (normalizedKernel Q)) (dimension f Q) (Spin.recolor a i)⟫_ℝ)) :
    x ∈ neutral (normalizedKernel Q) (dimension f Q) := by
  choose σ d hd using fun y : ↥(clusterLaws ν S f) =>
    Thermal.Dose.Recovery.spectral hν hS hf hw y.property
  let y : ↥(clusterLaws ν S f) := ⟨Q,h.cluster⟩
  have h' := from_family (Δ := fun z => dimension f z.val) (σ := σ) d hν hS hf y
  rw [(hd y).1] at h'
  exact h' x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Symmetry
