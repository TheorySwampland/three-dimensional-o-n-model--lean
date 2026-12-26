module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Product
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Products of finitely many absolutely convergent series. The
rectangles with one common finite set of indices are cofinal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Filter Finset
open scoped Topology

variable {ι J : Type*} [Fintype ι]

theorem pi_summable (v : ι → J → ℂ) (hv : ∀ i, Summable (v i)) :
    Summable (fun x : ι → J => ∏ i, v i (x i)) := by
  classical
  apply summable_norm_iff.mp
  refine summable_of_sum_le (c := ∏ i, ∑' n, ‖v i n‖) (fun _ => norm_nonneg _) ?_
  intro s
  let t (i : ι) := s.image fun x => x i
  have hs : s ⊆ Fintype.piFinset t :=
    fun x hx => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset t, ‖∏ i, v i (x i)‖ :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
    _ = ∏ i, ∑ n ∈ t i, ‖v i n‖ := by
      rw [prod_univ_sum t (fun i n => ‖v i n‖)]
      exact sum_congr rfl fun _ _ => norm_prod _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (fun i _ => (hv i).norm.sum_le_tsum _ fun _ _ => norm_nonneg _)

theorem pi_prod (v : ι → J → ℂ) (hv : ∀ i, Summable (v i)) :
    HasSum (fun x : ι → J => ∏ i, v i (x i)) (∏ i, ∑' n, v i n) := by
  classical
  let box (t : Finset J) := Fintype.piFinset (fun _ : ι => t)
  have hb : Tendsto box atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    filter_upwards [eventually_ge_atTop (s.biUnion fun x => univ.image x)] with t ht
    exact fun x hx => Fintype.mem_piFinset.mpr fun i =>
      ht (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_univ i)⟩)
  have h : Tendsto (fun s : Finset (ι → J) => ∑ x ∈ s, ∏ i, v i (x i)) atTop
      (𝓝 (∑' x : ι → J, ∏ i, v i (x i))) := (pi_summable v hv).hasSum
  have ht : Tendsto (fun t : Finset J => ∏ i, ∑ n ∈ t, v i n) atTop
      (𝓝 (∏ i, ∑' n, v i n)) :=
    tendsto_finsetProd univ fun i _ => (hv i).hasSum
  have he := tendsto_nhds_unique (h.comp hb)
    (ht.congr' (Eventually.of_forall fun t => prod_univ_sum (fun _ => t) v))
  rw [← he]
  exact (pi_summable v hv).hasSum

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
