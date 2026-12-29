module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut.Window
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Expand a block difference into products with at least one slot in
the removed strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut

open Critical Stress.Multiple.Expansion.Window QFTInfra.Foundation

def term (n : ℕ) (b : Block) (s : Finset (Fin b.n)) : Block :=
  ⟨b.n, b.l, fun j => if j ∈ s then band n (b.f j) else trim n (b.f j)⟩

theorem term_support (n : ℕ) {b : Block} (hb : b.compact) (s : Finset (Fin b.n))
    (j : Fin b.n) : tsupport ⇑((term n b s).f j) ⊆ tsupport ⇑(b.f j) := by
  by_cases hj : j ∈ s
  · simp only [term, ite_eq_left hj]
    exact fun _ hx => (band_tsupport n (hb j) hx).1
  · simp only [term, ite_eq_right hj]
    exact fun _ hx => (trim_tsupport n (hb j) hx).1

theorem term_compact (n : ℕ) {b : Block} (hb : b.compact) (s : Finset (Fin b.n)) :
    (term n b s).compact := by
  intro j
  change Fin b.n at j
  by_cases hj : j ∈ s
  · simpa only [term, ite_eq_left hj] using band_compact n (hb j)
  · simpa only [term, ite_eq_right hj] using trim_compact n (hb j)

/-- The block error consists exactly of those terms with a nonempty
set of slots in the removed strip. -/
theorem value_sub (n : ℕ) (b : Block) (φ : Field 2) :
    b.value φ - (b.map (trim n)).value φ =
      ∑ s ∈ (Finset.univ : Finset (Fin b.n)).powerset.erase ∅, (term n b s).value φ := by
  let f (j : Fin b.n) := φ (componentTest (b.l j) (band n (b.f j)))
  let g (j : Fin b.n) := φ (componentTest (b.l j) (trim n (b.f j)))
  have he (j : Fin b.n) : φ (b.tests j) = f j + g j := by
    simp only [Block.tests, f, g, band, componentTest, map_sub]
    abel
  have hterm (s : Finset (Fin b.n)) : (term n b s).value φ =
      (∏ j ∈ s, f j) * ∏ j ∈ Finset.univ \ s, g j := by
    have h : (term n b s).value φ = ∏ j, if j ∈ s then f j else g j := by
      unfold Block.value
      apply Finset.prod_congr rfl
      intro j _
      change Fin b.n at j
      by_cases hj : j ∈ s
      · simp only [Block.tests, term, f, ite_eq_left hj]
      · simp only [Block.tests, term, g, ite_eq_right hj]
    rw [h, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
  have hg : (b.map (trim n)).value φ = ∏ j, g j := rfl
  have hm : (∅ : Finset (Fin b.n)) ∈ (Finset.univ : Finset (Fin b.n)).powerset :=
    Finset.empty_mem_powerset _
  rw [hg, Block.value, Finset.prod_congr rfl (fun j _ => he j), Finset.prod_add,
    ← Finset.sum_erase_add _ _ hm]
  simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul, add_sub_cancel_right, hterm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut
