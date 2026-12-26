module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Budget
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Frame
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Enlarge

/-! Reindexing the marks by edge endpoints costs at most seven choices per
mark, including the site itself. Only the first endpoint needs to retain a
spatial restriction in the resulting kernel sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold
open Susceptibility.Torus (frame)
open Susceptibility.Path (near near_mem near_symm card_near)

variable {N : ℕ+} {D : ℝ}

section Graph

variable {V E : Type} [DecidableEq V] [Fintype E] (F : Frame N V E D)
  {H B : Finset V}

theorem sum_near (hH : ∀ x ∈ H, near F x ⊆ B) (g : V → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (∑ x ∈ H, ∑ z ∈ near F x, g z) ≤ 7 * ∑ z ∈ B, g z := by
  calc
    _ = ∑ x ∈ H, ∑ z ∈ B, if z ∈ near F x then g z else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hH x hx)]
    _ = ∑ z ∈ B, ∑ x ∈ H, if z ∈ near F x then g z else 0 := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hg z)
      have h : H.filter (fun x => z ∈ near F x) ⊆ near F z :=
        fun x hx => (near_symm F x z).mp (Finset.mem_filter.mp hx).2
      exact_mod_cast (Finset.card_le_card h).trans (card_near F z)

variable [Fintype V]

theorem sum_near_pair (hH : ∀ x ∈ H, near F x ⊆ B)
    (S : V → Finset V) (g : V → V → ℝ) (hg : ∀ z u, 0 ≤ g z u) :
    (∑ x ∈ H, ∑ y ∈ S x, ∑ z ∈ near F x, ∑ u ∈ near F y, g z u) ≤
      49 * ∑ z ∈ B, ∑ u, g z u := by
  calc
    _ ≤ ∑ x ∈ H, ∑ z ∈ near F x, 7 * ∑ u, g z u := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ => sum_near F
        (fun _ _ => Finset.subset_univ _) (g z) (hg z)
    _ ≤ 7 * ∑ z ∈ B, 7 * ∑ u, g z u :=
      sum_near F hH _ fun z => mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => hg z u)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]; norm_num

end Graph

variable {L : Side} {x y : Cube L}

theorem near_radius (G : Torus.Data N D) (hy : y ∈ near (frame G L) x) :
    radius (y-x) ≤ 1 := by
  rcases (near_mem _ _ _).mp hy with rfl | ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · simp
  · rw [radius_sub_comm]
    exact (target_radius e).le
  exact (target_radius e).le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
