module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Definition

/-! All comparisons and both field identities persist under entrywise
limits with a fixed profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open Filter
open scoped Topology

variable {I : Type} [Fintype I] {x A g : I → ℝ} {B H : I → I → ℝ} {K : Matrix I I ℝ}

theorem Basic.limit {x' A' : ℕ → I → ℝ} {B' H' : ℕ → I → I → ℝ} {K' : ℕ → Matrix I I ℝ}
    (h : ∀ n, Basic (x' n) (A' n) (B' n) (H' n) (K' n) g)
    (hx : ∀ i, Tendsto (fun n => x' n i) atTop (𝓝 (x i)))
    (ha : ∀ i, Tendsto (fun n => A' n i) atTop (𝓝 (A i)))
    (hb : ∀ i j, Tendsto (fun n => B' n i j) atTop (𝓝 (B i j)))
    (hh : ∀ i j, Tendsto (fun n => H' n i j) atTop (𝓝 (H i j)))
    (hk : ∀ i j, Tendsto (fun n => K' n i j) atTop (𝓝 (K i j))) :
    Basic x A B H K g where
  x_nonneg i := ge_of_tendsto' (hx i) fun n => (h n).x_nonneg i
  x_le i := le_of_tendsto' (hx i) fun n => (h n).x_le i
  A_lower i := le_of_tendsto_of_tendsto' ((hx i).pow 4) (ha i) fun n => (h n).A_lower i
  A_upper i := le_of_tendsto_of_tendsto' (ha i) ((hx i).pow 2) fun n => (h n).A_upper i
  B_nonneg i j := ge_of_tendsto' (hb i j) fun n => (h n).B_nonneg i j
  B_symm i j := tendsto_nhds_unique ((hb i j).congr fun n => (h n).B_symm i j) (hb j i)
  B_diag i := tendsto_nhds_unique ((hb i i).congr fun n => (h n).B_diag i) (ha i)
  B_lower i j := le_of_tendsto_of_tendsto' (((hx i).mul (hx j)).sub ((hk i j).const_mul 2))
    (hb i j) fun n => (h n).B_lower i j
  B_minor i j := le_of_tendsto_of_tendsto' ((ha i).mul (hx j))
    (((hx i).const_mul 2).mul (hb i j)) fun n => (h n).B_minor i j
  H_nonneg i j := ge_of_tendsto' (hh i j) fun n => (h n).H_nonneg i j
  H_upper i j := le_of_tendsto_of_tendsto' (hh i j) (((hx i).const_mul 2).mul (hk i j))
    fun n => (h n).H_upper i j
  H_le i j := le_of_tendsto_of_tendsto' (hh i j) (hx j) fun n => (h n).H_le i j
  H_sum i := tendsto_nhds_unique
    ((tendsto_finsetSum _ fun j _ => (hh i j).const_mul (g j)).congr fun n => (h n).H_sum i)
    (ha i)
  K_nonneg i j := ge_of_tendsto' (hk i j) fun n => (h n).K_nonneg i j
  K_le i j := le_of_tendsto' (hk i j) fun n => (h n).K_le i j
  K_symm i j := tendsto_nhds_unique ((hk i j).congr fun n => (h n).K_symm i j) (hk j i)
  K_sum i := tendsto_nhds_unique
    ((tendsto_finsetSum _ fun j _ => (hk i j).const_mul (g j)).congr fun n => (h n).K_sum i)
    (hx i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
