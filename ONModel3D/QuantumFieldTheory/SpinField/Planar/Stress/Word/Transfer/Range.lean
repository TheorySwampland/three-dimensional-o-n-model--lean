module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Level

/-! Compact ranges for reflected center tuples, with uniform distance from the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ι κ : Type} {C ρ : ℝ}

/-- Bounded and uniformly separated tuples of physical points. -/
def Enclosed (C ρ : ℝ) (y : ι → Point 2) : Prop :=
  (∀ i, ‖y i‖ ≤ C) ∧ ∀ i j, i ≠ j → ρ ≤ dist (y i) (y j)

theorem Enclosed.comp {y : ι → Point 2} (h : Enclosed C ρ y) {f : κ → ι}
    (hf : Function.Injective f) : Enclosed C ρ (y ∘ f) :=
  ⟨fun _ => h.1 _, fun i j hij => h.2 (f i) (f j) (hf.ne hij)⟩

theorem Enclosed.inj {y : ι → Point 2} (h : Enclosed C ρ y) (hρ : 0 < ρ) :
    Function.Injective y := by
  intro i j he
  by_contra hn
  exact (dist_pos.mp (hρ.trans_le (h.2 i j hn))) he

theorem compact_enclosed [Fintype ι] (hC : 0 ≤ C) (ρ : ℝ) :
    IsCompact {y : ι → Point 2 | Enclosed C ρ y} := by
  apply (isCompact_closedBall 0 C).of_isClosed_subset
  · unfold Enclosed
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j)))
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC]
    exact hy.1

theorem exists_enclosed [Fintype ι] {L : Set (ι → Point 2)} (hL : IsCompact L)
    (hi : ∀ y ∈ L, Function.Injective y) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ y ∈ L, Enclosed C ρ y := by
  obtain ⟨C, hb⟩ := hL.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : ι, i ≠ j → ∀ y ∈ L, r ≤ dist (y i) (y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    obtain ⟨R, hR, h⟩ := hL.exists_forall_le'
      (((continuous_apply i).dist (continuous_apply j)).continuousOn)
      (a := 0) (fun y hy => dist_pos.mpr ((hi y hy).ne hij))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr _ y hy
    exact (show r < R from hr).le.trans (h y hy)
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hr⟩ := (hp.and hs).exists
  exact ⟨max C 0, ρ, le_max_right _ _, hρ, fun y hy =>
    ⟨fun i => (norm_le_pi_norm y i).trans ((hb y hy).trans (le_max_left _ _)),
      fun i j hij => hr i j hij y hy⟩⟩

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
