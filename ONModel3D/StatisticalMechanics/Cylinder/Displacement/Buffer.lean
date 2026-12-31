module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Step
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Volume

/-! Distance margins at a separating cut. A site outside the boundary strip
is far from the entire frontier. A site inside the strip is far from either source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}

def Nearest (J : Torus L b d → Torus L b d → ℝ) : Prop :=
  ∀ i j, J i j ≠ 0 → gap i j ≤ 1

theorem apart.symm (h : apart r A B) : apart r B A := by
  intro i hi j hj
  change r ≤ gap i j
  rw [gap_comm]
  exact h _ hj _ hi

theorem apart.weaken (h : apart t A B) (hu : u ≤ t) : apart u A B :=
  fun x hx y hy => hu.trans (h x hx y hy)

theorem apart.disjoint (h : apart r A B) (hr : 0 < r) : Disjoint A B := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact hr.not_ge ((show r ≤ gap i i from h _ hi _ hj).trans_eq (gap_self _))

theorem apart.subset (h : apart r A Bᶜ) (hr : 0 < r) : A ⊆ B := by
  intro i hi
  exact by_contra fun he => Finset.disjoint_left.mp (h.disjoint hr) hi
    (Finset.mem_compl.mpr he)

theorem Nearest.star (hJ : Nearest J) (hj : j ∈ starSet J i) : gap i j ≤ 1 := by
  rcases mem_star.mp hj with rfl|hne
  · rw [gap_self]; exact zero_le_one
  · exact hJ i j hne

theorem Nearest.off (hJ : Nearest J) (hf : ∀ j ∈ U, r < gap i j) :
    apart (r-1) U (starSet J i) := by
  intro j hj k hk
  change r-1 ≤ gap j k
  rw [gap_comm]
  linarith only [gap_triangle i k j,hJ.star hk,hf _ hj]

theorem Nearest.away (hJ : Nearest J) (hi : i ∉ strip r S) :
    ∀ j ∈ Predict.frontier J S, r < gap i j := by
  intro j hj
  obtain ⟨hj,k,hk,hne⟩ := Finset.mem_filter.mp hj
  refine lt_of_not_ge fun hg => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩)
  · exact ⟨j,hj,mem_disk.mpr (hg.trans (le_add_of_nonneg_right zero_le_one))⟩
  · exact ⟨k,Finset.mem_compl.mpr hk,mem_disk.mpr
      ((gap_triangle i j k).trans (add_le_add hg (hJ _ _ hne)))⟩

/-- The marked source can lie on either side of the cut. -/
def Side (t : ℝ) (B S : Finset (Torus L b d)) : Prop :=
  apart t B S ∨ apart t B Sᶜ

theorem Side.frontier (h : Side t B S) (hJ : Nearest J) :
    apart (t-1) (Predict.frontier J S) B := by
  apply apart.symm
  intro i hi j hj
  obtain ⟨hj,k,hk,hne⟩ := Finset.mem_filter.mp hj
  change t-1 ≤ gap i j
  rcases h with h|h
  · exact (sub_le_self _ zero_le_one).trans (h _ hi _ hj)
  · have he : t ≤ gap i k := h _ hi _ (Finset.mem_compl.mpr hk)
    linarith only [he,gap_triangle i j k,hJ _ _ hne]

theorem Side.near (h : Side t B S) (hJ : Nearest J) (hi : i ∈ strip r S)
    (hj : j ∈ starSet J i) : ∀ k ∈ B, t-r-2 ≤ gap j k := by
  intro k hk
  have he : ∃ x : Torus L b d, gap i x ≤ r+1 ∧ t ≤ gap k x := by
    obtain ⟨_,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := Finset.mem_filter.mp hi
    rcases h with h|h
    · exact ⟨x,mem_disk.mp hx',h _ hk _ hx⟩
    · exact ⟨y,mem_disk.mp hy',h _ hk _ hy⟩
  obtain ⟨x,hx,hx'⟩ := he
  rw [gap_comm]
  have hg : gap j i ≤ 1 := by rw [gap_comm]; exact hJ.star hj
  linarith only [hx,hx',hg,gap_triangle k j x,gap_triangle j i x]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
