module

public import ONModel3D.Definition
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! A common empty distance interval for the finite set of bad sites. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open Finset Metric
open scoped Classical NNReal ENNReal

private theorem separated_cover {X : Type*} [PseudoMetricSpace X] (S : Finset X)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ P : Finset X, P ⊆ S ∧ (P : Set X).Pairwise (fun x y => r < dist x y) ∧
      ∀ x ∈ S, ∃ z ∈ P, dist x z ≤ r := by
  let ε : ℝ≥0 := ⟨r, hr⟩
  have hε : (ε : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr).symm
  let C := maximalSeparatedSet ε (S : Set X)
  have hC : C ⊆ (S : Set X) := maximalSeparatedSet_subset
  have hfinite : C.Finite := S.finite_toSet.subset hC
  have htop : packingNumber ε (S : Set X) ≠ ⊤ :=
    ne_of_lt ((packingNumber_le_encard_self _).trans_lt (by simp))
  refine ⟨hfinite.toFinset, fun x hx => hC (hfinite.mem_toFinset.mp hx), ?_, ?_⟩
  · intro x hx y hy hxy
    have hs := isSeparated_maximalSeparatedSet (ε := ε) (A := (S : Set X))
      (hfinite.mem_toFinset.mp hx) (hfinite.mem_toFinset.mp hy) hxy
    change (ε : ℝ≥0∞) < edist x y at hs
    rw [edist_dist, hε] at hs
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hs
  · intro x hx
    obtain ⟨z, hz, hd⟩ := isCover_maximalSeparatedSet htop hx
    refine ⟨z, hfinite.mem_toFinset.mpr hz, ?_⟩
    change edist x z ≤ (ε : ℝ≥0∞) at hd
    rw [edist_dist, hε] at hd
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp hd

private theorem empty_band (S : Finset Site) {K : ℕ} (hS : S.card ≤ K)
    (c u : Fin (K ^ 2 + 1) → ℝ)
    (hdis : Pairwise fun j k => Disjoint (Set.Icc (c j / 10) (10 * u j))
      (Set.Icc (c k / 10) (10 * u k))) :
    ∃ j, ∀ x ∈ S, ∀ y ∈ S, dist x y ∉ Set.Icc (c j / 10) (10 * u j) := by
  by_contra! h
  have hp (j : Fin (K ^ 2 + 1)) :
      ∃ p : Site × Site, p ∈ S ×ˢ S ∧ dist p.1 p.2 ∈ Set.Icc (c j / 10) (10 * u j) := by
    obtain ⟨x, hx, y, hy, hd⟩ := h j
    exact ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, hd⟩
  choose f hf using hp
  have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin (K ^ 2 + 1))))
    (t := S ×ˢ S) f (fun j _ => (hf j).1) (fun j _ k _ he => by
      by_contra hjk
      have hk : dist (f j).1 (f j).2 ∈ Set.Icc (c k / 10) (10 * u k) := by
        rw [he]
        exact (hf k).2
      exact Set.disjoint_left.mp (hdis hjk) (hf j).2 hk)
  have hsq : S.card * S.card ≤ K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hS hS
  simp only [card_univ, Fintype.card_fin, card_product] at hcard
  omega

/-- A single band suffices for every bad lattice site. Each good center
covers its own clump and is farther than the outer radius from all others. -/
theorem choose (S : Finset Site) {K : ℕ} {R : ℝ} (hR : 0 < R)
    (hn : ¬ ∃ Q : Finset Site, Q ⊆ S ∧ Q.card = K ∧
      (Q : Set Site).Pairwise (fun x y => R ≤ dist x y))
    (c u : Fin (K ^ 2 + 1) → ℝ) (hc : ∀ j, 10 * R ≤ c j) (hu : ∀ j, c j ≤ u j)
    (hdis : Pairwise fun j k => Disjoint (Set.Icc (c j / 10) (10 * u j))
      (Set.Icc (c k / 10) (10 * u k))) :
    ∃ j, ∃ P : Finset Site, P ⊆ S ∧ P.card ≤ K ∧
      (P : Set Site).Pairwise (fun x y => 10 * u j < dist x y) ∧
      ∀ x ∈ S, ∃ z ∈ P, dist x z ≤ c j / 2 ∧
        ∀ w ∈ P, w ≠ z → 2 * u j < dist x w := by
  obtain ⟨Q, hQS, hsep, hcover⟩ := separated_cover S hR.le
  have hQ : Q.card ≤ K := by
    apply le_of_lt
    by_contra! h
    obtain ⟨Q', hs, hcard⟩ := exists_subset_card_eq h
    exact hn ⟨Q', hs.trans hQS, hcard, fun _ hx _ hy hxy => (hsep (hs hx) (hs hy) hxy).le⟩
  obtain ⟨j, hj⟩ := empty_band Q hQ c u hdis
  have hc' : 0 ≤ c j / 10 := by linarith only [hc j, hR]
  obtain ⟨P, hPQ, hsep', hcover'⟩ := separated_cover Q hc'
  have hfar : (P : Set Site).Pairwise (fun x y => 10 * u j < dist x y) := by
    intro x hx y hy hxy
    exact lt_of_not_ge (fun h => hj x (hPQ hx) y (hPQ hy) ⟨(hsep' hx hy hxy).le, h⟩)
  refine ⟨j, P, hPQ.trans hQS, (card_le_card hPQ).trans hQ, hfar, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcover x hx
  obtain ⟨z, hz, hyz⟩ := hcover' y hy
  have hxz : dist x z ≤ c j / 2 := by
    linarith only [dist_triangle x y z, hxy, hyz, hc j, hR]
  refine ⟨z, hz, hxz, fun w hw hne => ?_⟩
  linarith only [hfar hz hw hne.symm, dist_triangle_left z w x, hxz, hu j, hc']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
