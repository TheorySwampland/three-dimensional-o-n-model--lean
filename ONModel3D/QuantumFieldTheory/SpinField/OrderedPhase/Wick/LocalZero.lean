module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TestMul
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Tile
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Vanishing on neighborhoods in the product of the supports implies
vanishing on the given tests. A Lebesgue number fixes the mesh before
the finite sums in all the slots are expanded by multilinearity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {n : ℕ}

theorem sum_testMul_tile (f : RealTest) {ψ : RealTest} {ε : ℝ} {hε : 0 < ε}
    {S : Finset Site} (hs : ∀ x ∈ tsupport (⇑f), ∑ k ∈ S, tile ψ ε hε k x = 1) :
    ∑ k ∈ S, testMul (tile ψ ε hε k) f = f := by
  ext x
  simp only [sum_apply,testMul_apply,← Finset.sum_mul]
  by_cases hx : f x = 0
  · rw [hx,mul_zero]
  · rw [hs x (subset_tsupport (⇑f) hx),one_mul]

private theorem exists_localZero_radius {F : (Fin n → RealTest) → ℝ} {K : Set (Config 2 n)}
    (hk : IsCompact K) (h : ∀ x ∈ K, LocalZero F x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ g : Fin n → RealTest,
      (∀ i, HasCompactSupport (⇑(g i))) → (∀ i y, g i y ≠ 0 → dist y (x i) < δ) → F g = 0 := by
  choose d hd hz using fun z : K => h z.val z.property
  have hcov : K ⊆ ⋃ z : K, Metric.ball z.val (d z) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hd _)⟩
  obtain ⟨δ,hδ,hsub⟩ := lebesgue_number_lemma_of_metric hk (fun _ => Metric.isOpen_ball) hcov
  refine ⟨δ,hδ,?_⟩
  intro x hx g hg hnear
  obtain ⟨z,hz'⟩ := hsub x hx
  apply hz z g hg
  intro i y hy
  have hball : Function.update x i y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,dist_pi_lt_iff hδ]
    intro j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact hnear i y hy
    · rw [Function.update_of_ne hji,dist_self]
      exact hδ
  have hdist := (dist_pi_lt_iff (hd z)).mp (Metric.mem_ball.mp (hz' hball)) i
  rwa [Function.update_self] at hdist

theorem eq_zero_of_localZero (F : (Fin n → RealTest) →ₘₗ[ℝ] ℝ)
    (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (h : ∀ x : Config 2 n, (∀ i, x i ∈ tsupport (⇑(f i))) → LocalZero F x) :
    F f = 0 := by
  let K := {x : Config 2 n | ∀ i, x i ∈ tsupport (⇑(f i))}
  have hk : IsCompact K := isCompact_pi_infinite fun i => (hf i).isCompact
  obtain ⟨δ,hδ,hz⟩ := exists_localZero_radius hk h
  let ε := min 1 (δ/5)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : 2 * ε + 2 * ε < δ := by
    have he : ε ≤ δ/5 := min_le_right _ _
    linarith
  obtain ⟨ψ,_,_,hout,hs⟩ := exists_partition_bump
  have hU : IsCompact (⋃ i, tsupport (⇑(f i))) := isCompact_iUnion fun i => (hf i).isCompact
  obtain ⟨_,_,hw⟩ := exists_tile_window ψ hout hs hU
  obtain ⟨S,_,hS⟩ := hw ε hε (min_le_left _ _)
  let g (i : Fin n) (k : Site) := testMul (tile ψ ε hε k) (f i)
  have hfg : f = fun i => ∑ k ∈ S, g i k := by
    funext i
    exact (sum_testMul_tile (f i) (fun x hx => hS x (Set.mem_iUnion.mpr ⟨i,hx⟩))).symm
  rw [hfg,F.map_sum_finset g (fun _ => S)]
  apply Finset.sum_eq_zero
  intro r _
  by_contra hn
  have hne (i : Fin n) : ∃ y, g i (r i) y ≠ 0 := by
    by_contra! hall
    apply hn
    apply F.map_coord_zero i
    ext y
    exact hall y
  choose x hx using hne
  have hmem : x ∈ K := fun i =>
    tsupport_testMul_right _ _ (subset_tsupport (⇑(g i (r i))) (hx i))
  have hd (i : Fin n) (y : Point 2) (hy : g i (r i) y ≠ 0) :
      dist y (latticePoint ε (r i)) ≤ 2 * ε :=
    Metric.mem_closedBall.mp (tsupport_tile_subset hout hε (r i)
      (tsupport_testMul_left _ _ (subset_tsupport (⇑(g i (r i))) hy)))
  apply hn
  apply hz x hmem _ (fun i => hasCompactSupport_testMul_right _ (hf i))
  intro i y hy
  exact (dist_triangle_right y (x i) (latticePoint ε (r i))).trans_lt
    ((add_le_add (hd i y hy) (hd i (x i) (hx i))).trans_lt hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
