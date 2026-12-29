module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction

/-! The finite union of window supports gives an outer bound in
physical units. The strict inner inequality excludes all lattice
sites in the closed integer box, including the reciprocal endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Scaling StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Planar.Recovery (location)

variable {S : LatticeFamily}

theorem Cell.support (X : Cell outside) (hS : IsRawField S) (a z : Spacing) :
    ∃ R : ℕ, DependsOn (sample hS a z X.row)
      ((box R \ box ⌊a.val⁻¹⌋₊ : Finset Site) : Set Site) := by
  let E := ⋃ j : Fin X.n, tsupport ⇑(X.test j)
  have he : IsCompact E := isCompact_iUnion fun j => (X.inside j).1
  obtain ⟨M,hM⟩ := he.isBounded.exists_norm_le
  obtain ⟨R,hR⟩ := exists_nat_gt (M / a.val)
  have hr := (div_lt_iff₀ a.property).mp hR
  have hsite (j : Fin X.n) (x : Site) (hx : location a x ∈ tsupport ⇑(X.test j)) :
      x ∈ box R \ box ⌊a.val⁻¹⌋₊ := by
    have hu := (hM _ (Set.mem_iUnion.mpr ⟨j,hx⟩)).trans_lt hr
    have hl : 1 < ‖location a x‖ := (X.inside j).2 hx
    rw [show ‖location a x‖ = a.val * ‖x‖ from norm_sample_site a x] at hu hl
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_box_norm.mpr ?_,fun hin => ?_⟩
    · rw [mul_comm] at hu
      exact (lt_of_mul_lt_mul_right hu a.property.le).le
    · have hx' := (mem_box_norm.mp hin).trans (Nat.floor_le (inv_nonneg.mpr a.property.le))
      exact hl.not_ge ((mul_le_mul_of_nonneg_left hx' a.property.le).trans_eq
        (mul_inv_cancel₀ a.property.ne'))
  refine ⟨R,?_⟩
  intro σ τ heq
  apply congrArg X.rule
  refine funext fun (j : Fin X.n) => ?_
  simp only [smul_apply,smul_eq_mul]
  congr 1
  apply ((lattice_scaled hS (fun _ => z) a).2 σ _).unique
  apply ((lattice_scaled hS (fun _ => z) a).2 τ _).congr_fun
  intro x
  by_cases hx : location a x ∈ tsupport ⇑(X.test j)
  · rw [heq x (hsite j x hx)]
  have hz : X.test j (location a x) = 0 :=
    Function.notMem_support.mp fun h => hx (subset_tsupport _ h)
  have hz' : componentTest (N := 2) (X.color j) (X.test j) (location a x) = 0 := by
    exact (componentTest_apply (N := 2) (X.color j) (X.test j) _).trans (by rw [hz,zero_smul])
  unfold location at hz'
  erw [hz']
  simp

theorem Cell.depends (X : Cell outside) (hS : IsRawField S) (a z : Spacing) :
    DependsOn (sample hS a z X.row) ((Set.univ : Set Site) \ (box ⌊a.val⁻¹⌋₊ : Set Site)) := by
  obtain ⟨R,hR⟩ := X.support hS a z
  intro σ τ h
  exact hR fun x hx => h x ⟨Set.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
