module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Layer

/-! Finite digit tables exhaust an arbitrary planar site record and
approximate the true conditional expectation with its original bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator.Plane (place layer block block_mono mem_block)
open Scaling.Equator.Plane.Bridge.Bits (table table_le mono)
open Scaling.Equator.Contact.Outer.Entry.Reveal (seen seen_le digits_sup increasing)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Classical in
private def retained (A : Set Sweep.Site) (n : ℕ) := (layer n).filter fun i => i ∈ A

private theorem mem_retained {A : Set Sweep.Site} {n : ℕ} {x : Sweep.Site} :
    x ∈ retained A n ↔ x ∈ layer n ∧ x ∈ A := by
  classical
  exact Finset.mem_filter

private theorem retained_mono (A : Set Sweep.Site) : Monotone (retained A) := by
  intro n m h x hx
  have hx' := mem_retained.mp hx
  have hxL := hx'.1
  simp only [layer,Fintype.mem_piFinset,Finset.mem_Icc] at hxL
  refine mem_retained.mpr ⟨?_,hx'.2⟩
  simp only [layer,Fintype.mem_piFinset,Finset.mem_Icc]
  intro i
  have hi := hxL i
  omega

private theorem retained_image (A : Set Sweep.Site) (n : ℕ) :
    place '' (↑(retained A n) : Set Sweep.Site) = (place '' A) ∩ (box n : Set Site) := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hi₁,hi₂⟩ := mem_retained.mp hi
    exact ⟨⟨i,hi₂,rfl⟩,Scaling.Equator.Plane.Weight.member.mpr hi₁⟩
  · rintro ⟨⟨i,hi,rfl⟩,hib⟩
    exact ⟨i,mem_retained.mpr ⟨Scaling.Equator.Plane.Weight.member.mp hib,hi⟩,rfl⟩

private theorem retained_sup (A : Set Sweep.Site) :
    (⨆ n, table (block n (retained A n))) = seen A := by
  have hs : (⨆ n, seen ↑(retained A n)) = seen A := by
    simpa only [seen,retained_image] using CenterPlane.iSup_observed 2 (place '' A)
  rw [← hs]
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
  · have h : table (block n (retained A n)) ≤ seen ↑(retained A n) :=
      (le_iSup (fun m => table (block m (retained A n))) n).trans_eq (digits_sup _)
    exact h.trans (le_iSup (fun m => seen ↑(retained A m)) n)
  · rw [← digits_sup (retained A n)]
    refine iSup_le fun m => ?_
    exact (mono (block_mono (le_max_right n m) (retained_mono A (le_max_left n m)))).trans
      (le_iSup (fun k => table (block k (retained A k))) (max n m))

/-- Conditional expectation in any planar site record is the mean-square
limit of bounded digit tables supported in that same record. -/
theorem conditional_readings (ν : ProbabilityMeasure Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ σ, |f σ| ≤ 1) (A : Set Sweep.Site) :
    ∃ b : ℕ → Reading, (∀ i j, j ∈ (b i).s → j.1 ∈ A) ∧
      Square ν.toMeasure (fun i => (b i).value) (ν.toMeasure[f | seen A]) := by
  let P (i : ℕ) := block i (retained A i)
  have hI : MemLp f 2 ν.toMeasure :=
    MemLp.of_bound hf.aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb σ))
  have hT := increasing ν.toMeasure (D := fun i => table (P i))
    (fun _ => table_le _) (fun i j h => mono (block_mono h (retained_mono A h))) (retained_sup A)
  have hS := hT.project (X := f) (Z := fun _ => f) hI (fun _ => hI)
    ⟨hI,fun _ => hI,by simp⟩
  choose b hfit hb' using fun i => Recovery.Plane.Embedding.Local.digit ν hf hb (P i)
  refine ⟨b,fun i j hj => ?_,hS.fixed,fun i => (hS.varying i).ae_eq (hb' i).symm,?_⟩
  · rw [hfit i] at hj
    exact (mem_retained.mp (mem_block.mp hj).1).2
  · refine hS.limit.congr fun i => integral_congr_ae ?_
    filter_upwards [hb' i] with σ hσ
    simp only [Function.comp_apply,id_eq,hσ]

/-- The exterior of any physical hole, at one spacing, has bounded
finitely supported true-angle approximants of its conditional mean. -/
theorem conditional_exterior_readings (ν : ProbabilityMeasure Ω) {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ 1) (a : Spacing) (Y : Set ℂ) :
    ∃ b : ℕ → Reading, (∀ i j, j ∈ (b i).s → planePosition a j.1 ∉ Y) ∧
      Square ν.toMeasure (fun i => (b i).value) (ν.toMeasure[f | sampledInformation a Yᶜ]) := by
  let A := planePosition a ⁻¹' Yᶜ
  obtain ⟨b,hfit,hs⟩ := conditional_readings ν hf hb A
  exact ⟨b,hfit,by simpa only [A,seen,sampledInformation,Recovery.Cell.information_eq] using hs⟩

theorem conditional_reading (ν : ProbabilityMeasure Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ σ, |f σ| ≤ 1) (a : Spacing) (Y : Set ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Reading, (∀ j ∈ b.s, planePosition a j.1 ∉ Y) ∧
      (∫ σ, (b.value σ - (ν.toMeasure[f | sampledInformation a Yᶜ]) σ)^2 ∂ν.toMeasure) < ε := by
  obtain ⟨b,hfit,hs⟩ := conditional_exterior_readings ν hf hb a Y
  obtain ⟨n,hn⟩ := (hs.limit.eventually_lt_const hε).exists
  exact ⟨b n,hfit n,hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict
end
