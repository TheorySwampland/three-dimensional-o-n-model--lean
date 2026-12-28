module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Compact

/-! A finite partition of the spin pattern space with uniformly
small oscillation of the conditional density difference, simultaneously
for all exteriors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

variable {Z Y ι : Type} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Fintype ι]
    {F : Z × Y → ℝ} {ε : ℝ}

/-- Continuous bins, independent of the exterior, with total mass one. -/
structure Bins (φ : ι → C(Y, ℝ)) : Prop where
  pos : ∀ j y, 0 ≤ φ j y
  sum : ∀ y, ∑ j, φ j y = 1

theorem fine (hF : Continuous F) (hε : 0 < ε) :
    ∃ (I : Finset Y) (φ : ↥I → C(Y, ℝ)), Bins φ ∧
      ∀ i y, φ i y ≠ 0 → ∀ z, |F (z,y) - F (z,i.val)| ≤ ε := by
  let g : C(Y,C(Z,ℝ)) := ContinuousMap.curry
    (⟨fun p => F (p.2,p.1), hF.comp continuous_swap⟩ : C(Y × Z,ℝ))
  let U (x : Y) := {y | ‖g y - g x‖ < ε}
  have ho (x : Y) : IsOpen (U x) :=
    isOpen_lt (g.continuous.sub continuous_const).norm continuous_const
  have hc : Set.univ ⊆ ⋃ x, U x := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    change ‖g y - g y‖ < ε
    rwa [sub_self, norm_zero]
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have hi : Set.univ ⊆ ⋃ i : ↥I, U i.val := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (hI hy)
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hxy⟩
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : ↥I => U i.val)
    (fun i => ho i.val) hi
  refine ⟨I,φ,⟨φ.nonneg,fun y => ?_⟩,?_⟩
  · simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (Set.mem_univ y)
  intro i y hy z
  have hb : ‖g y - g i.val‖ < ε := hφ i (subset_closure (show y ∈ Function.support (φ i) from hy))
  exact (Real.norm_eq_abs _).symm.trans_le (((g y - g i.val).norm_coe_le_norm z).trans hb.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end
