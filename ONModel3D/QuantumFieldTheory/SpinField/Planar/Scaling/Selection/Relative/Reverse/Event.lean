module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.DLR

/-! Finite word indicators acting on the formal test space. Only
the partition of unity and the product on nested words are used.
These facts are unchanged by choosing representatives almost
everywhere with respect to the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse

open Module MvPowerSeries
open Meet.Reading (project)
open scoped Classical

variable {A ι : Type} [Fintype A] {W : Type*} [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]
    {S T : Finset Site}

structure Events (A ι : Type) [Fintype A] (W : Type*) [AddCommGroup W]
    [Module (MvPowerSeries ι ℝ) W] where
  mark : ∀ S : Finset Site, (↥S → A) → Module.End (MvPowerSeries ι ℝ) W
  total : ∀ S w, ∑ x, mark S x w = w
  nested : ∀ {S T : Finset Site} (h : S ⊆ T) x y w,
    mark S x (mark T y w) = if project h y = x then mark T y w else 0

namespace Events

variable (C : Events A ι W)

theorem by_atoms (T : Finset Site) (f g : Module.End (MvPowerSeries ι ℝ) W)
    (he : ∀ y w, f (C.mark T y w) = g (C.mark T y w)) : f = g := by
  apply LinearMap.ext
  intro w
  rw [← C.total T w,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => he _ _

theorem marginal (h : S ⊆ T) (x : ↥S → A) (w : W) :
    (∑ y : ↥T → A with project h y = x, C.mark T y w) = C.mark S x w := by
  conv_rhs => rw [← C.total T w,map_sum]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => (C.nested h x y w).symm

theorem empty (x : ↥(∅ : Finset Site) → A) (w : W) : C.mark ∅ x w = w := by
  have hs (y : ↥(∅ : Finset Site) → A) : y = x := by
    funext i
    exact (Finset.notMem_empty _ i.property).elim
  have h := C.total ∅ w
  rw [Finset.sum_eq_single x] at h
  · exact h
  · exact fun y _ hy => (hy (hs y)).elim
  · exact fun hx => (hx (Finset.mem_univ x)).elim

def tail (i : Site) (S : Finset Site) (x : ↥(insert i S) → A) : ↥S → A :=
  project (Finset.subset_insert i S) x

def head (i : Site) (S : Finset Site) (x : ↥(insert i S) → A) : ↥({i} : Finset Site) → A :=
  project (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i S)) x

omit [Fintype A] in
private theorem split_word (i : Site) (S : Finset Site) (x y : ↥(insert i S) → A)
    (ht : tail i S y = tail i S x) (hh : head i S y = head i S x) : y = x := by
  funext j
  rcases j with ⟨j,hj⟩
  rcases Finset.mem_insert.mp hj with rfl|h
  · exact congrFun hh ⟨_,Finset.mem_singleton_self _⟩
  exact congrFun ht ⟨_,h⟩

theorem insert_mark (i : Site) (S : Finset Site) (x : ↥(insert i S) → A) (w : W) :
    C.mark (insert i S) x w = C.mark S (tail i S x) (C.mark {i} (head i S x) w) := by
  let T := insert i S
  suffices C.mark T x = (C.mark S (tail i S x)).comp (C.mark {i} (head i S x)) from
    DFunLike.congr_fun this w
  apply C.by_atoms T
  intro y v
  rw [LinearMap.comp_apply,C.nested (Finset.Subset.refl T),
    C.nested (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i S))]
  change (if y = x then C.mark T y v else 0) =
    C.mark S _ (if head i S y = head i S x then C.mark T y v else 0)
  by_cases he : head i S y = head i S x
  · rw [ite_eq_left he,C.nested (Finset.subset_insert i S)]
    exact if_congr (Iff.intro (fun h => h ▸ rfl) (fun h => split_word i S x y h he)) rfl rfl
  have hn : y ≠ x := fun h => he (congrArg (head i S) h)
  rw [ite_eq_right hn,ite_eq_right he,map_zero]

variable [Fintype ι] {F : ι → MvPowerSeries ι ℝ} {E : Type*}

def law (R : System F E W) (u : W) : Pattern A → MvPowerSeries ι ℝ :=
  fun x => R.value (C.mark x.1 x.2 u)

theorem projective (R : System F E W) (u : W) : Projective (C.law R u) := by
  intro S T h x
  simp only [law,← map_sum,C.marginal h x]

end Events
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse
end
