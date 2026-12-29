module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Reciprocal

/-! Compare the change of the punctured conditional to one full posterior increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}
open Meet.Reading.Orbit (source step constant)

variable {b : ℕ} {K : Channel b A}

open Letter.Reverse.Events (head tail)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem adjoin_eq (i : Site) (S : Finset Site) (x : ↥(insert i S) → A) :
    adjoin i S (head i S x) (tail i S x) = x := by
  funext j
  rw [adjoin]
  split
  · rename_i h
    exact congrArg x (Subtype.ext h.symm)
  rfl

variable [Nonempty A] (hk : K.push q = q)

theorem tower (h : S ⊆ T) (y : ↥T → A) (f : Hilbert q) :
    (source hk).average T y ((source hk).localize S f) =
      (source hk).average S (project h y) f := by
  rw [Sample.localize_apply,Sample.projection,Sample.average_expand _ h]

theorem on_atom (h : S ⊆ T) (hi : i ∈ S) (x : ↥({i} : Finset Site) → A) (y : ↥T → A)
    (hx : project (singleton_subset_iff.mpr (h hi)) y = x) :
    (source hk).average T y ((source hk).localize (S.erase i) ((Hilbert.tests q).word {i} x)) *
      (source hk).average T y ((source hk).localize S (step hk (reciprocal K q {i} x))) = 1 := by
  obtain ⟨U,hu,rfl⟩ : ∃ U : Finset Site, i ∉ U ∧ S = insert i U :=
    ⟨S.erase i,notMem_erase _ _,(insert_erase hi).symm⟩
  rw [erase_insert hu,tower hk ((subset_insert i U).trans h),tower hk h]
  have he : head i U (project h y) = x := hx
  have hh := inverse hk hu x (tail i U (project h y))
  rw [← he,adjoin_eq] at hh
  rw [he] at hh
  exact hh

private theorem inverse_sub {a c u v : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
    (hu : a*u = 1) (hv : c*v = 1) : |a-c| ≤ |u-v| := by
  have he : a-c = (a*c)*(v-u) := by
    rw [mul_sub,mul_assoc,mul_comm a c,mul_assoc,hv,hu,mul_one,mul_one]
  rw [he,abs_mul,abs_mul,abs_sub_comm v u]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans hc)

/-- The change of a missing-letter probability, restricted to that
letter, is dominated by the full posterior increment. -/
theorem compare_atom (h : S ⊆ T) (hi : i ∈ S) (x : ↥({i} : Finset Site) → A) (y : ↥T → A) :
    let Q := source hk
    let f := (Hilbert.tests q).word {i} x
    let g := step hk (reciprocal K q {i} x)
    |Q.average T y (cut {i} x (Q.localize (T.erase i) f - Q.localize (S.erase i) f))| ≤
      |Q.average T y (Q.localize T g - Q.localize S g)| := by
  intro Q f g
  let H := singleton_subset_iff.mpr (h hi)
  rw [cut_average hk H]
  split
  · rename_i hx
    rw [map_sub,map_sub]
    refine inverse_sub ?_ ?_ (on_atom hk (Subset.refl T) (h hi) x y hx)
      (on_atom hk h hi x y hx)
    · rw [tower hk (erase_subset i T)]
      exact conditional_bound hk _ _ _ _
    rw [tower hk ((erase_subset i S).trans h)]
    exact conditional_bound hk _ _ _ _
  rw [abs_zero]
  exact abs_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
