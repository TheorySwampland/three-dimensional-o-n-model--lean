module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Assembly

/-! Generator tests for the bipolar cone in a real Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double

open Thermal.Dose.Neutral (Acute Generates)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H}

def generated (S : Set H) : ProperCone ℝ H :=
  ProperCone.innerDual (ProperCone.innerDual S : Set H)

theorem generates (S : Set H) : Generates (generated S) S := by
  constructor
  · intro y hy
    refine ProperCone.mem_innerDual.mpr fun x hx => ?_
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp hx hy
  · intro x hx y hy
    exact ProperCone.mem_innerDual.mp hy
      (ProperCone.mem_innerDual.mpr fun z hz => by rw [real_inner_comm]; exact hx z hz)

theorem generated_acute (h : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪x,y⟫_ℝ) :
    Acute (generated S) :=
  (generates S).acute h

theorem generated_map (T : H →L[ℝ] H) (h : ∀ x ∈ S, T x ∈ S) :
    ∀ x ∈ generated S, T x ∈ generated S :=
  fun _ hx => (generates S).expand T (fun x hx => (generates S).inside (h x hx)) hx

theorem generated_submodule (N : Submodule ℝ H) (hn : IsClosed (N : Set H)) (h : S ⊆ N) :
    ∀ x ∈ generated S, x ∈ N := by
  intro x hx
  have test (y : H) (hy : y ∈ Nᗮ) : 0 ≤ ⟪y,x⟫_ℝ := by
    refine (generates S).test y (fun z hz => ?_) _ hx
    rw [real_inner_comm]
    exact ((Submodule.mem_orthogonal _ _).mp hy z (h hz)).ge
  rw [← hn.submodule_topologicalClosure_eq,← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun y hy => le_antisymm ?_ (test y hy)
  have ht := test (-y) (Nᗮ.neg_mem hy)
  rwa [inner_neg_left,neg_nonneg] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double
end
