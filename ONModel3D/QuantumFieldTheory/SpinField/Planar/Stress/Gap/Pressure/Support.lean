module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Locality of the two annular weights

An outer edge with nonzero coupling cannot have an endpoint strictly
inside the interface. Both endpoints would then be part of the inner
graph, where that edge has already been counted.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian

variable {R : ℕ} {w : Site → ℝ}

private theorem graph_support (o : ↥(volume R)) {A : Finset Site}
    {J : ↥(incidentBonds (volume R)) → ℝ} (ha : A ⊆ volume R)
    (he : ∀ e, J e ≠ 0 → e.val.1 ∈ A ∧ target e.val ∈ A) :
    Supported (region (volume R) A) (Twist.graphWeight (first o) (last o) J) := by
  intro z v h
  refine Twist.graphWeight_congr _ _ _ fun e h' => ?_
  obtain ⟨hx, hy⟩ := he e h'
  exact ⟨h _ (by simp [first, WallGate.index, ha hx, hx]),
    h _ (by simp [last, WallGate.index, ha hy, hy])⟩

theorem source_support (o : ↥(volume R)) (hw : ∀ x ∉ middle R, w x = 0) :
    Supported (region (volume R) (left R)) (source o w) := by
  have hi : Supported (region (volume R) (left R)) (induced betaChi o (left R)) :=
    graph_support o (left_subset _) fun _ he => of_not_not fun h => he (ite_eq_right h)
  intro z v h
  refine congrArg₂ (· * ·) (hi z v h) (congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_))
  by_cases hm : i.val ∈ middle R
  · rw [h i (mem_region.mpr (middle_subset R hm))]
  · rw [hw i.val hm, zero_mul, zero_mul]

theorem outside_support (hR : 0 < R) (o : ↥(volume R)) :
    Supported (region (volume R) (right R)) (outside o) := by
  refine graph_support o Finset.sdiff_subset fun e he => ?_
  have hf : e.val.1 ∈ volume R ∧ target e.val ∈ volume R := by
    by_contra hn
    have h : XY.freeCoupling betaChi (volume R) (volume R) e = 0 := ite_eq_right hn
    exact he (le_antisymm ((remainder_le R e).trans_eq h) (remainder_nonneg _ _))
  have ha : ¬ (e.val.1 ∈ left R ∧ target e.val ∈ left R) := by
    intro h
    exact he (by simp [remainder, XY.freeCoupling, h, hf])
  have hi : e.val ∉ incidentBonds (box (8*R-1)) := by
    intro h
    have hm : neighborhood (box (8*R-1)) ⊆ box (8*R) :=
      (Critical.Activation.neighborhood_box _).trans (Critical.Cut.box_subset (by omega))
    exact ha ⟨Finset.mem_sdiff.mpr ⟨hm (endpoints_mem h).1, (Finset.mem_sdiff.mp hf.1).2⟩,
      Finset.mem_sdiff.mpr ⟨hm (endpoints_mem h).2, (Finset.mem_sdiff.mp hf.2).2⟩⟩
  exact ⟨Finset.mem_sdiff.mpr ⟨hf.1, fun h => hi (mem_incident.mpr (.inl h))⟩,
    Finset.mem_sdiff.mpr ⟨hf.2, fun h => hi (mem_incident.mpr (.inr h))⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
