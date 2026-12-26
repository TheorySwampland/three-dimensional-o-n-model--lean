module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Average
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Occurrence
import Mathlib.Tactic

/-! Every continuous irreducible type of the full orthogonal group occurs
in some finite tensor power. The first such power characterizes DegreeLE. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

theorem exists_occurs (hR : IsType R) : ∃ n : ℕ, Occurs R n := by
  obtain ⟨n,i,j,v,h⟩ := exists_observation hR
  have hf : averaged hR j ≠ 0 := by
    intro he
    exact h (congrArg (fun A : Carrier d →ₗ[ℂ] Tensor N (Fin n) => A v i) he)
  exact ⟨n,averaged hR j,injective hR (averaged_equivariant hR j) hf,
    averaged_equivariant hR j⟩

theorem exists_degree (hR : IsType R) : ∃ n : ℕ, DegreeLE R (n:ℝ) := by
  obtain ⟨n,h⟩ := exists_occurs hR
  exact ⟨n,h.degreeLE le_rfl⟩

open scoped Classical

/-- The first tensor order containing this type. -/
def least (hR : IsType R) : ℕ := Nat.find (exists_occurs hR)

theorem occurs_least (hR : IsType R) : Occurs R (least hR) :=
  Nat.find_spec (exists_occurs hR)

theorem least_le (hR : IsType R) {n : ℕ} (hn : Occurs R n) : least hR ≤ n :=
  Nat.find_min' (exists_occurs hR) hn

theorem degreeLE_iff (hR : IsType R) {b : ℝ} : DegreeLE R b ↔ (least hR:ℝ) ≤ b := by
  constructor
  · rintro ⟨n,hn,h⟩
    exact (Nat.cast_le.mpr (least_le hR h)).trans hn
  exact (occurs_least hR).degreeLE

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
