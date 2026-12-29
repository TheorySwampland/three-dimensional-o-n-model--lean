module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Support

/-! Every fixed finite test is uniformly bounded and uses finitely
many sites outside the exact wall in each row. -/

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

variable (hS : IsRawField S)

theorem observe_bound (A : Test) :
    ∃ D > (0 : ℝ), ∀ a z σ, |observe hS a z A σ| ≤ D := by
  induction A using Finsupp.induction_linear with
  | zero => exact ⟨1,one_pos,by simp⟩
  | add A B hA hB =>
    obtain ⟨D,hD,h₁⟩ := hA
    obtain ⟨E,hE,h₂⟩ := hB
    refine ⟨D+E,add_pos hD hE,fun a z σ => ?_⟩
    rw [map_add,ContinuousMap.add_apply]
    exact (abs_add_le ..).trans (add_le_add (h₁ a z σ) (h₂ a z σ))
  | single X c =>
    refine ⟨|c|+1,by positivity,fun a z σ => ?_⟩
    rw [observe_atom,ContinuousMap.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (X.apply_bound _)).trans
      (le_add_of_nonneg_right zero_le_one)

theorem observe_support (A : Test) (a z : Spacing) :
    ∃ R : ℕ, DependsOn (observe hS a z A)
      ((box R \ box ⌊a.val⁻¹⌋₊ : Finset Site) : Set Site) := by
  induction A using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact ⟨0,fun _ _ _ => rfl⟩
  | add A B hA hB =>
    obtain ⟨N,h₁⟩ := hA
    obtain ⟨M,h₂⟩ := hB
    refine ⟨max N M,?_⟩
    rw [map_add]
    intro σ τ he
    have hz (k : ℕ) (hk : k ≤ max N M) :
        Set.EqOn σ τ ((box k \ box ⌊a.val⁻¹⌋₊ : Finset Site) : Set Site) := by
      intro x hx
      exact he x (Finset.sdiff_subset_sdiff (Cut.box_subset hk) (Finset.Subset.refl _) hx)
    rw [ContinuousMap.add_apply,ContinuousMap.add_apply]
    exact congrArg₂ (· + ·) (h₁ (fun x hx => hz N (le_max_left ..) hx))
      (h₂ (fun x hx => hz M (le_max_right ..) hx))
  | single X c =>
    obtain ⟨N,hN⟩ := X.support hS a z
    rw [observe_atom]
    exact ⟨N,fun _ _ h => congrArg (c * ·) (hN h)⟩

theorem pairing_pulse (h : Aligned L b a u) (Δ : ℝ) (G : ℝ → ℝ) (H : Dipole)
    (r w : ℕ → ℝ) (j i : ℕ) (A : Test) :
    Infrared.pairing (L i).state (layer L G H r u w j 1 i) (pulse hS Δ a z j i A) =
      form hS Δ a z L G H r w j i A := by
  refine h.read G H r w j i ?_
  obtain ⟨N,hN⟩ := observe_support hS A (scaledMesh (beat j) (a i)) (scaledUnit Δ (beat j) (z i))
  exact hN.mono fun _ hx => (Finset.mem_sdiff.mp hx).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
