module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Envelope.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Sum

/-! One scaled matching bound controls the free and normalized response columns. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Envelope

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open QFTInfra.Foundation
open Uniqueness.Rank.Radial.Angular
open NonGaussian.Bridge.Arm
open Reheat.Reconstruction (Balanced)
open Uniqueness.Rank.Radial.Angular.Lattice (gap gap_one)
open Response (major edges)
open scoped Topology

variable {α C u : ℝ} {n r R : ℕ} {q : Fin n → Bool}

open Detect (Row)
open Heat.Sign (charge)
open Reheat.Reconstruction (unbalanced)

variable {β B N : ℝ} {ν : Collision.State} {a b : Site}

theorem columns (hν : Row β ν) (hu : 0 ≤ u) (hR : 2*r+1 ≤ R)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hl : Strong β 128 (response ν a b N) R B)
    (z : Config 2 n) (x : Fin n → Site) (hx : ∀ j, x j ∈ box r)
    (h : ∀ i j, i ≠ j → u^2 * pairCost β r (x j) (x i) ≤ C * gap α (z i) (z j))
    (q : Fin n → Bool) :
    u^n * |readCharge ν (charge q x)| ≤ major α C q z ∧
    u^n * |response ν a b N (Heat.cosine (charge q x))| ≤ B * major α C q z := by
  by_cases hq : Balanced q
  · let y : Fin n → Panel.Point r := fun i => ⟨x i,hx i⟩
    obtain ⟨⟨k,hk⟩,ht⟩ := cap_major hν.pos.le hu hR z y hq h
    have hm := hk.row hν hR
    rw [one_mul,← read_cosine] at hm
    have hr := Probe.read_charge hν.pos.le (by decide) hR hB hl hk
    refine ⟨(mul_le_mul_of_nonneg_left hm (pow_nonneg hu n)).trans ht,?_⟩
    refine (mul_le_mul_of_nonneg_left hr (pow_nonneg hu n)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht hB
  have ha : Length.Return.Active ν := ⟨β,Length.in_band hν.band,hν.state⟩
  have hv := Response.major_nonneg α hC q z
  rw [unbalanced ha hq,response,Panel.outer_unbalanced hν a b hq]
  simp only [zero_div,abs_zero,mul_zero]
  exact ⟨hv,mul_nonneg hB hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Envelope
