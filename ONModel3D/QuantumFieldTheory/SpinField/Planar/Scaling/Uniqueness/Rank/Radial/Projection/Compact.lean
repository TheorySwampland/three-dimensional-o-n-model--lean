module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Bound

/-!
# A finite list that works near one law

The approximants are chosen before changing the law. At the reference
law they cover a compact coefficient ball. Continuity of the scalar
pairings makes the same finite cover valid for all nearby laws.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Set Submodule Module Filter Metric
open scoped Topology InnerProductSpace

variable {X κ : Type*} [TopologicalSpace X] [Fintype κ]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {p : X} {b : ∀ x, κ → E x}

theorem continuous_distance (hg : ∀ i j, Continuous (fun x => ⟪b x i,b x j⟫_ℝ))
    {w : ∀ x, E x} (hn : Continuous (fun x => ‖w x‖))
    (hw : ∀ i, Continuous (fun x => ⟪w x,b x i⟫_ℝ)) :
    Continuous (fun q : X × (κ → ℝ) => ‖w q.1 - Fintype.linearCombination ℝ (b q.1) q.2‖) := by
  have hi : Continuous (fun q : X × (κ → ℝ) =>
      ⟪w q.1,Fintype.linearCombination ℝ (b q.1) q.2⟫_ℝ) := by
    simp only [Fintype.linearCombination_apply,inner_sum,real_inner_smul_right]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul ((hw i).comp continuous_fst)
  have hs : Continuous (fun q : X × (κ → ℝ) =>
      ‖w q.1 - Fintype.linearCombination ℝ (b q.1) q.2‖^2) := by
    simp only [norm_sub_sq_real]
    exact (((hn.comp continuous_fst).pow 2).sub (continuous_const.mul hi)).add
      ((continuous_synthesis hg).pow 2)
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hs.sqrt

theorem finite_cover {I : Type*} {f : I → X × (κ → ℝ) → ℝ} {ε : ℝ}
    (hf : ∀ i, Continuous (f i)) (hp : ∀ c : κ → ℝ, ∃ i, f i (p,c) < ε) :
    ∃ s : Finset I, ∀ᶠ x in 𝓝 p, ∀ c ∈ closedBall (0 : κ → ℝ) 2, ∃ i ∈ s, f i (x,c) < ε := by
  let K := closedBall (0 : κ → ℝ) 2
  have hk : IsCompact K := isCompact_closedBall _ _
  let U (i : I) := {c | f i (p,c) < ε}
  have hU (i) : IsOpen (U i) :=
    isOpen_lt ((hf i).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hs : K ⊆ ⋃ i, U i := fun c _ => Set.mem_iUnion.mpr (hp c)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U hU hs
  refine ⟨s,hk.eventually_forall_of_forall_eventually fun c hc => ?_⟩
  obtain ⟨i,hi,hc'⟩ := Set.mem_iUnion₂.mp (hs hc)
  exact ((hf i).continuousAt.eventually (gt_mem_nhds (show f i (p,c) < ε from hc'))).mono
    fun _ h => ⟨i,hi,h⟩

theorem cover_basis {I : Type*} {w : ∀ x, I → E x} {ε : ℝ}
    (hg : ∀ i j, Continuous (fun x => ⟪b x i,b x j⟫_ℝ)) (hb : Orthonormal ℝ (b p))
    (hn : ∀ i, Continuous (fun x => ‖w x i‖)) (hw : ∀ i j, Continuous (fun x => ⟪w x i,b x j⟫_ℝ))
    (hp : ∀ c : κ → ℝ, ∃ i, ‖w p i - Fintype.linearCombination ℝ (b p) c‖ < ε) :
    ∃ s : Finset I, ∀ᶠ x in 𝓝 p, ∀ y ∈ span ℝ (range (b x)), ‖y‖ ≤ 1 →
      ∃ i ∈ s, ‖w x i - y‖ < ε := by
  let f := fun (i : I) (q : X × (κ → ℝ)) => ‖w q.1 i - Fintype.linearCombination ℝ (b q.1) q.2‖
  have hf (i) : Continuous (f i) := continuous_distance hg (hn i) (hw i)
  obtain ⟨s,hs⟩ := finite_cover hf hp
  refine ⟨s,?_⟩
  filter_upwards [hs,coefficient_bound hg hb] with x hs' h' y hy hy'
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hy
  have he : Fintype.linearCombination ℝ (b x) c = y := by
    rw [Fintype.linearCombination_apply]
    exact hc
  have hm : c ∈ closedBall (0 : κ → ℝ) 2 := by
    rw [mem_closedBall,dist_zero_right]
    exact (h' c).trans (by rw [he]; exact mul_le_of_le_one_right (by norm_num) hy')
  rw [← he]
  exact hs' c hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
