module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Split
import Mathlib.Tactic.Linarith

/-! The total discarded weight is bounded by one, independently of the
number of pieces. At distinct points it vanishes at every sufficiently
fine resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover

open Critical Filter QFTInfra.Foundation Metric
open scoped Topology Classical

variable {k n : ℕ} (P : Cover k)

def missed (x : Config 2 n) : ℝ :=
  ∑ v ∈ P.lost n, ∏ i, P.weight (v i) (x i)

theorem missed_mem (x : Config 2 n) : P.missed x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn (v : P.Label n) : 0 ≤ ∏ i, P.weight (v i) (x i) :=
    Finset.prod_nonneg fun i _ => P.nonneg _ _
  refine ⟨Finset.sum_nonneg fun v _ => hn v,?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (P.lost n))
    (fun v _ _ => hn v)).trans ?_
  rw [← Fintype.prod_sum (fun i j => P.weight j (x i))]
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun _ _ => P.nonneg _ _)
    (fun i _ => P.total (x i))

theorem missed_zero (p : ∀ k, Cover k) {x : Config 2 n} (hx : Function.Injective x) :
    ∀ᶠ k in atTop, (p k).missed x = 0 := by
  have ht : Tendsto (fun k => 4 * width k) atTop (𝓝 0) := by
    simpa only [width,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  have hd (i j : Fin n) : ∀ᶠ k in atTop, i ≠ j → 4 * width k < dist (x i) (x j) := by
    by_cases hij : i = j
    · exact .of_forall fun _ hn => (hn hij).elim
    exact (ht.eventually_lt_const (dist_pos.mpr (hx.ne hij))).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hd i)] with k hk
  refine Finset.sum_eq_zero fun v hv => ?_
  by_contra h
  apply (Finset.mem_filter.mp hv).2
  intro i j hij
  have hm (a : Fin n) : dist (x a) (v a).val < width k :=
    mem_ball.mp ((p k).small (v a) (subset_tsupport _
      (Finset.prod_ne_zero_iff.mp h a (Finset.mem_univ _))))
  have hj := hm j
  rw [dist_comm] at hj
  linarith only [hm i,hj,hk i j hij,dist_triangle (x i) (v i).val (x j),
    dist_triangle (v i).val (v j).val (x j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover
end
