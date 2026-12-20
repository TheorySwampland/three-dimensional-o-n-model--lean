module

public import ONModel3D.StatisticalMechanics.CenterKernel.Slab
public import ONModel3D.StatisticalMechanics.CenterKernel.Plan
import Mathlib.Algebra.BigOperators.Intervals

/-! Sum the costs of consecutive pairs of layers. Each site of the strip
is charged at most twice, center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

variable {N : ℕ+}

theorem continuous_distance (S : Finset Site) :
    Continuous (Function.uncurry (distance (N := N) S)) := by
  simp only [Function.uncurry_def, distance]
  fun_prop

theorem distance_sum (k : Fin 3) (L : ℕ) (m : Mode) {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b)
    (σ τ : SpinConfiguration N) :
    (∑ j ∈ Finset.Ico a b,
      (distance (skin k L m j) σ τ + distance (skin k L m (j+1)) σ τ)) ≤
        2 * distance (strip k L m a b) σ τ := by
  let F (j : ℕ) := distance (region k L m j) σ τ
  have hm : Monotone F := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg (region_mono k L m h) fun _ _ _ => sq_nonneg _
  have hs (j : ℕ) : distance (skin k L m j) σ τ = F j - F (j-1) :=
    Finset.sum_sdiff_eq_sub (region_mono k L m (Nat.sub_le j 1))
  have ht : distance (strip k L m a b) σ τ = F b - F (a-1) :=
    Finset.sum_sdiff_eq_sub (region_mono k L m ((Nat.sub_le a 1).trans hb))
  have he := Finset.sum_Ico_sub (fun j => F (j-1)) hb
  simp only [Nat.add_sub_cancel] at he
  simp only [hs, Nat.add_sub_cancel, Finset.sum_add_distrib, he,
    Finset.sum_Ico_sub F hb, ht, two_mul]
  exact add_le_add (sub_le_sub (hm (Nat.sub_le _ _)) le_rfl)
    (sub_le_sub le_rfl (hm (Nat.sub_lt ha Nat.one_pos).le))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
