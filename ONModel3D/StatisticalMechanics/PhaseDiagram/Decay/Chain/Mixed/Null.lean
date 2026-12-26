module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Grid

/-! Separate harmonicity, uniformly for any mixed-colour words of bounded length. The
test Laplacian stays off the other points. No condition is imposed on their shadows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L m : ℕ} {κ Λ : ℝ} {f : Fin N → ℝ} {p : Fin m → Space}
  {φ ψ : Space → ℝ} {u : Space}

open Metric Set
open Tensor (point_apply point_sub abs_apply_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (laplacian compact_laplacian continuous_laplacian)

/-- Compactness in the rescaled positions. -/
theorem Context.null_near (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hκ : 0 < κ) (Λ : ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hL : 1 ≤ L) (hs : tsupport φ ⊆ ball 0 L) {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∀ᶠ R in atTop, ∀ (p : Fin m → Space), p ∈ separated m κ (2 * |Λ|) (tsupport φ) →
      ∀ W : List (Label N), W.length ≤ m → Table i κ Λ R W →
      (∀ d ∈ W, ∃ k, point R d.site = p k) →
        |probe i j ν R f W (sample R L (laplacian φ))| ≤ η := by
  have h1 : {z : ℕ × (Fin m → Space) | ∀ W : List (Label N),
      W.length ≤ m → Table i κ Λ z.1 W →
        (∀ d ∈ W, ∃ k, point z.1 d.site = z.2 k) →
          |probe i j ν z.1 f W (sample z.1 L (laplacian φ))| ≤ η} ∈
      atTop ×ˢ 𝓝ˢ (separated m κ (2 * |Λ|) (tsupport φ)) := by
    refine (separated_compact m κ _ _).mem_prod_nhdsSet_of_forall fun p hp =>
      H.calm hf hκ Λ hL (fun k l he => ?_) hφ hc hs (fun k hk => ?_) η hη
    · by_contra hn
      have h2 := hp.2.1 k l hn
      rw [he,sub_self,norm_zero] at h2
      linarith
    · have h2 := hp.2.2 k _ hk
      rw [dist_self] at h2
      linarith
  filter_upwards [Eventually.curry h1] with R hR p hp using hR.self_of_nhdsSet _ hp

/-- The mixed version of `Chain.NullWord`, with a magnetic direction in the unit ball. -/
theorem Context.null_uniform (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hκ : 0 < κ) (Λ : ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hL : 1 ≤ L) (hs : tsupport φ ⊆ ball 0 L) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∀ᶠ R in atTop, ∀ W : List (Label N), W.length ≤ n → Table i κ Λ R W →
      (∀ d ∈ W, ∀ y ∈ tsupport φ, κ ≤ dist (point R d.site) y) →
        |probe i j ν R f W (sample R L (laplacian φ))| ≤ η := by
  filter_upwards [eventually_ge_atTop 1,eventually_all.mpr fun k : Fin (n+1) =>
    H.null_near hf hκ Λ hφ hc hL hs hη k.val] with R hR h1 W hn hW hd
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  let p (k : Fin W.length) := point R (W.get k).site
  have h2 : p ∈ separated W.length κ (2 * |Λ|) (tsupport φ) := by
    refine ⟨fun k => Tensor.norm_le_of_apply (abs_nonneg _) fun a => ?_,fun k l hkl => ?_,
      fun k => hd _ (List.get_mem _ _)⟩
    · rw [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hr]
      exact (coord_le _ _).trans ((hW.size _ (List.get_mem _ _)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hr.le))
    · have h3 := norm_site_le hR ((W.get k).site - (W.get l).site)
      rw [← dist_eq_norm,point_sub] at h3
      exact le_of_mul_le_mul_right ((hW.scattered.2 k l hkl).trans h3) hr
  refine h1 ⟨W.length,by omega⟩ p h2 W le_rfl hW fun d hd => ?_
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hd
  exact ⟨k,rfl⟩

/-- A word of separated labels, all at the listed points, in lattice units. -/
def Located (i : Fin N) (p : Fin m → Space) (W : ℕ → List (Label N)) : Prop :=
  ∃ (κ Λ : ℝ) (n : ℕ), 0 < κ ∧ ∀ᶠ R in atTop, (W R).length ≤ n ∧ Table i κ Λ R (W R) ∧
    ∀ d ∈ W R, ∃ k, d.site = corner R (p k)

/-- The Laplacian pairs to zero with every word off its support. -/
theorem Context.null_test (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    {W : ℕ → List (Label N)} (hW : Located i p W)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hL : 1 ≤ L) (hs : tsupport φ ⊆ ball 0 L) (hp : ∀ k, p k ∉ tsupport φ) :
    Tendsto (fun R => test i j ν f W L R (laplacian φ)) atTop (𝓝 0) := by
  obtain ⟨κ,Λ,n,hκ,h1⟩ := hW
  have h2 (k) : ∃ r : ℝ, 0 < r ∧ ball (p k) r ⊆ (tsupport φ)ᶜ :=
    Metric.isOpen_iff.mp (isClosed_tsupport φ).isOpen_compl (p k) (hp k)
  choose r hr hr' using h2
  obtain ⟨δ,hδ,h3⟩ := exists_lower r (fun _ => True) fun k _ => hr k
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have h4 : ∀ᶠ R : ℕ in atTop, ∀ k, dist (point R (corner R (p k))) (p k) < δ / 2 :=
    eventually_all.mpr fun k => Metric.tendsto_nhds.mp (point_corner_limit tendsto_id (p k))
      _ (half_pos hδ)
  filter_upwards [h1,h4,H.null_uniform hf (show 0 < min κ (δ/2) by positivity)
    Λ hφ hc hL hs (half_pos hη) n] with R ⟨hn,hW,hp'⟩ h5 h6
  rw [Real.dist_eq,sub_zero,test_eq]
  refine (h6 _ hn (hW.mono (min_le_left _ _) le_rfl) (fun d hd y hy => ?_)).trans_lt (half_lt_self hη)
  obtain ⟨k,hk⟩ := hp' d hd
  rw [hk]
  refine (min_le_right _ _).trans (le_of_not_gt fun he => ?_)
  exact hr' k (mem_ball.mpr ((dist_triangle y _ (p k)).trans_lt (by
    rw [dist_comm y]
    linarith [h3 k trivial,h5 k]))) hy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
