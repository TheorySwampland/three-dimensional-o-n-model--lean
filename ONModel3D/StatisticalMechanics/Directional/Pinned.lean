module

public import ONModel3D.StatisticalMechanics.Directional.Deletion
public import ONModel3D.StatisticalMechanics.Directional.Column

/-! For a test away from the pinned site, only its remaining incident
edges contribute to the oscillation. See ising-ii/random.md, lines 95–110. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {i : Site}

theorem pinned_oscillation (U : Finset Site) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) {F : SpinConfiguration N → ℝ} {S : Finset Site}
    (hf : DependsOn F (S : Set Site)) (hi : i ∉ S) (s t : Spin N) (d : Site → ℝ)
    (h : ∀ j ∈ around U i, ∀ v : Boundary N,
      |M.mean (U.erase i) z (Function.update v (j,i) s) σ F -
       M.mean (U.erase i) z (Function.update v (j,i) t) σ F| ≤ d j) :
    |M.pinned U z b σ F i s - M.pinned U z b σ F i t| ≤ ∑ j ∈ around U i, d j := by
  have he (r : Spin N) :
      M.pinned U z b σ F i r = M.mean (U.erase i) z (pin b i r) σ F := by
    unfold pinned
    refine M.mean_eq _ _ _ fun η => hf fun x hx => ?_
    have hxi : x ≠ i := ne_of_mem_of_not_mem (show x ∈ S from hx) hi
    simp only [fillRegion, Function.update_of_ne hxi]
  rw [he s, he t]
  exact pin_difference (U := U) (i := i) (fun v => M.mean (U.erase i) z v σ F)
    d b s t (fun _ _ hv => M.mean_agree z hv σ F) h

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
