module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Bound
import Mathlib.Tactic.Ring

/-! The wall of the truncated predictor leaves space for an annular
report. Both radii are rounded on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Correlation (tick tick_unit tick_add)

theorem gap (a : Spacing) (j k : ℕ) :
    16 * ⌊(scaledMesh (beat (j+4+k)) a).val⁻¹⌋₊ ≤ ⌊(scaledMesh (beat j) a).val⁻¹⌋₊ := by
  apply Nat.le_floor
  let x := (scaledMesh (beat (j+4+k)) a).val⁻¹
  have hx : 0 < x := inv_pos.mpr (scaledMesh _ _).property
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  change 16 * (a.val / tick (j+4+k))⁻¹ ≤ (a.val / tick j)⁻¹
  rw [inv_div,inv_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ a.property.le
  rw [tick_add,tick_add,show tick 4 = 1/16 by norm_num [tick],
    show 16*(tick j * (1/16) * tick k) = tick j * tick k by ring]
  exact mul_le_of_le_one_right (tick_unit j).1.le (tick_unit k).2

theorem pulse_support (hS : IsRawField S) (Δ : ℝ) (a z : ℕ → Spacing)
    (j k : ℕ) (A : Test) :
    ∃ R : ℕ → ℕ, ∀ i, DependsOn (pulse hS Δ a z j i A)
      (Panel.outer (scaledMesh (beat (j+4+k)) ∘ a) R i : Set Site) := by
  choose R hR using fun i =>
    observe_support hS A (scaledMesh (beat j) (a i)) (scaledUnit Δ (beat j) (z i))
  refine ⟨R,fun i => (hR i).mono ?_⟩
  exact Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff
    (Finset.Subset.refl _) (Cut.box_subset (gap (a i) j k)))

theorem Aligned.read_pulse (h : Aligned L b a u) (hS : IsRawField S) (Δ : ℝ) (G : ℝ → ℝ)
    (H : Dipole) (r w : ℕ → ℝ) (j k i : ℕ) (A : Test) :
    Infrared.pairing (L i).state (layer L G H r u w (j+4+k) 1 i) (pulse hS Δ a z j i A) =
      form hS Δ a z L G H r w j i A := by
  refine h.read G H r w (j+4+k) i ?_
  obtain ⟨R,hR⟩ := pulse_support hS Δ a z j k A
  refine (hR i).mono (fun x hx hmem => (Finset.mem_sdiff.mp hx).2 ?_)
  exact Cut.box_subset (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)) hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
