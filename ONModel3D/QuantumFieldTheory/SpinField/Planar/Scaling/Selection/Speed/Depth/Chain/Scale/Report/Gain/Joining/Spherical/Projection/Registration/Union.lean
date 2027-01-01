module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At each radius the covered area is subadditive under pooling,
even for nested chains. Consequently the price of a pooled nonempty
collection is at most the product of the original prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Atlas MeasureTheory

variable [Fintype J]

theorem pool_density (g : J → Graph) (r : ℝ) :
    Gap.density (pool g).point (pool g).initialScale r ≤
      ∑ j, Gap.density (g j).point (g j).initialScale r := by
  have ht : Gap.cover (pool g).point (pool g).initialScale r ⊆
      ⋃ j, Gap.cover (g j).point (g j).initialScale r := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨j,k⟩,rfl⟩ := (position g).surjective i
    rw [pool_initial] at hi
    rw [pool_point] at hx
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨k,hi,hx⟩⟩
  unfold Gap.density Gap.mass
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    ((measureReal_mono ht).trans (measureReal_iUnion_fintype_le _)) (by positivity)

theorem pool_gap (g : J → Graph) (s : ℝ) : (pool g).gap s ≤ ∑ j, (g j).gap s := by
  unfold Graph.gap Gap.total
  rw [← integral_finsetSum _ (fun j _ => Gap.integrable (g j).initial_pos _ s)]
  exact integral_mono (Gap.integrable (pool g).initial_pos _ s)
    (integrable_finsetSum _ fun j _ => Gap.integrable (g j).initial_pos _ s) (pool_density g)

variable [Nonempty J]

theorem pool_extent (F : Frame κ) (g : J → Graph) (s : ℝ) :
    Model.extent F (pool g) s ≤ ∑ j, Model.extent F (g j) s := by
  have hj : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  simp only [Model.extent,pool_length,pool_count,Nat.cast_sum,Finset.sum_add_distrib,
    Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,← Finset.mul_sum]
  exact add_le_add (add_le_add (add_le_add hj le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_left (pool_gap g s) (gapRate_pos _).le)

theorem Model.pool_price (M : Model F) (g : J → Graph) (s : ℝ) :
    M.price s (pool g) ≤ ∏ j, M.price s (g j) := by
  unfold Model.price
  rw [pool_count,pool_length,prod_mul_distrib,prod_mul_distrib,
    prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,← Real.exp_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pool_extent F g s) M.loss_pos.le))
    (mul_nonneg (pow_pos M.cost_pos _).le (pow_pos M.mark_pos _).le)


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
