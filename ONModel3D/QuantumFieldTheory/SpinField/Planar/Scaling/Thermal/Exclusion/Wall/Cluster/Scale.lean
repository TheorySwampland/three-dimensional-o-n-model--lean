module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Restricting a large thermal table to the unit box preserves its
single-box estimates. Each label acquires a zero-one multiplier,
including every label entering the vacuum subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics (incident_mono)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table
open Thermal.Dose.Forest (thermal)
open Thermal.Dose.Cumulant (block truncate corrected mean)
open Thermal.Dose.Prediction (group observe)
open Stress.Fixed (prediction prediction_smul prediction_nonneg)

variable {I : Type} [DecidableEq I] {A : Finset I} {M n J k : ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {a H : ℝ}

private def gate (n : ℕ) (e : LatticeBond) : ℝ :=
  if e ∈ incidentBonds (box (1 * n)) then 1 else 0

private theorem thermal_unit (hM : 1 ≤ M) (e : LatticeBond) (σ : SpinConfiguration 2) :
    thermal ν T 1 n e σ = gate n e * thermal ν T M n e σ := by
  unfold thermal gate
  by_cases h : e ∈ incidentBonds (box (1 * n))
  · have he : e ∈ incidentBonds (box (M * n)) :=
      incident_mono (Critical.Cut.box_subset (Nat.mul_le_mul_right _ hM)) h
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left he, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

private theorem block_unit (hM : 1 ≤ M) (x : I → LatticeBond) (A : Finset I) :
    block ν T 1 n x A = (∏ i ∈ A, gate n (x i)) * block ν T M n x A := by
  unfold block Partition.cumul Partition.loga
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Partition.moment, Thermal.Dose.Cumulant.mean, thermal_unit hM,
    Finset.prod_mul_distrib, integral_const_mul]
  have he : (∏ S ∈ π.parts, ∏ i ∈ S, gate n (x i)) = ∏ i ∈ A, gate n (x i) := by
    conv_rhs => rw [← π.biUnion_parts, Finset.prod_biUnion π.supIndep.pairwiseDisjoint]
    rfl
  rw [he]
  ring

private theorem corrected_unit (hM : 1 ≤ M) (x : I → LatticeBond) (A : Finset I)
    (σ : SpinConfiguration 2) :
    corrected ν T 1 n J x A σ =
      (∏ i ∈ A, gate n (x i)) * corrected ν T M n J x A σ := by
  have he (S : Finset I) :
      (Partition.single (fun i => thermal ν T 1 n (x i) σ) -
        truncate J (block ν T 1 n x)) S =
      (∏ i ∈ S, gate n (x i)) * (Partition.single (fun i => thermal ν T M n (x i) σ) -
        truncate J (block ν T M n x)) S := by
    simp only [Partition.Series.sub_apply, Partition.single, truncate, Partition.Series.cut,
      block_unit hM, thermal_unit hM, Finset.prod_mul_distrib]
    split_ifs <;> ring
  rw [corrected, corrected, Partition.wick_eq, Partition.wick_eq, Partition.expo, Partition.expo,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [he]
  let G : Finset I → ℝ := (Partition.single (fun i => thermal ν T M n (x i) σ) -
    truncate J (block ν T M n x))
  change (∏ S ∈ π.parts, (∏ i ∈ S, gate n (x i)) * G S) =
    (∏ i ∈ A, gate n (x i)) * ∏ S ∈ π.parts, G S
  rw [Finset.prod_mul_distrib]
  have hi : (∏ S ∈ π.parts, ∏ i ∈ S, gate n (x i)) = ∏ i ∈ A, gate n (x i) := by
    conv_rhs => rw [← π.biUnion_parts, Finset.prod_biUnion π.supIndep.pairwiseDisjoint]
    rfl
  rw [hi]

theorem local_unit (hM : 1 ≤ M) (h : Thermal.Dose.Prediction.Local ν T M n J k a H) :
    Thermal.Dose.Prediction.Local ν T 1 n J k a H := by
  intro m x flag j S hS z hz l hl hd
  obtain ⟨t,ht,hp⟩ := h x flag j S hS z hz l hl hd
  refine ⟨t,ht,?_⟩
  let c := ∏ i ∈ S.filter Thermal.Dose.Cumulant.heat, gate n (x i)
  have hc : |c| ≤ 1 := by
    unfold c
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _)
      (fun i _ => ?_)).trans_eq (by simp)
    unfold gate
    split <;> simp
  have he : observe (x z).1 (group ν T 1 n J x flag j S) =
      c • observe (x z).1 (group ν T M n J x flag j S) := by
    funext σ
    simp only [observe, group, corrected_unit hM, c, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [he, prediction_smul]
  exact (mul_le_of_le_one_left (prediction_nonneg _ _) hc).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
