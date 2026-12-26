module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Order
import Mathlib.Tactic

/-! Prescribe the integer lengths in a cyclic list of diagonal windows.
Two powers of size p remain in each unused part of a gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Diagonal (span)
open Finset

theorem telescope (t : ℕ → ℤ) (i : Fin m) :
    (∑ j ∈ Iio i, (t (j.val+1) - t j.val)) = t i.val - t 0 := by
  rw [← sum_range_sub t i.val]
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hj => mem_range.mpr (Fin.lt_def.mp (mem_Iio.mp hj))
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have h := mem_range.mp hj
    exact ⟨⟨j, h.trans i.isLt⟩, mem_Iio.mpr (Fin.lt_def.mpr h), rfl⟩

theorem gaps {p : ℕ} (K : Fin m → ℕ) (t : ℕ → ℤ) (L : ℕ+)
    (ht : t m = t 0 + L.val)
    (h : ∀ i : Fin m, (↑(6*p + 2*K i) : ℤ) ≤ t (i.val+1) - t i.val) :
    ∃ q : Fin m → ℕ, (∀ i, 2*p ≤ q i) ∧
      (∑ i, span p (K i) (q i)) = L.val ∧
      ∀ i, (↑(∑ j ∈ Iio i, span p (K j) (q j)) : ℤ) = t i.val - t 0 := by
  let q (i : Fin m) := (t (i.val+1) - t i.val - ↑(2*(2*p + K i))).toNat
  have he (i) : (span p (K i) (q i) : ℤ) = t (i.val+1) - t i.val := by
    have hi := h i
    unfold span q
    omega
  refine ⟨q,fun i => ?_,?_,fun i => ?_⟩
  · have hi := h i
    unfold q
    omega
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => t (j+1) - t j), sum_range_sub, ht]
    omega
  rw [Nat.cast_sum]
  simp_rw [he]
  exact telescope t i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
