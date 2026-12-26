module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Definition

/-! The row bounds pass to smaller doses by comparison on a common
finite support. Separation and admissibility depend only on the sites
that carry a nonzero dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian

theorem Chain.Allowed.restrict {I : Type} {v w : I → ℝ} {S : I → I → Prop}
    {P N : List (Bool × I)} (h : Chain.Allowed v S P N) (hs : ∀ i, w i ≠ 0 → v i ≠ 0) :
    Chain.Allowed w S P N where
  plain := h.plain
  source x hx j hj := h.source x hx j (hs j hj)
  target y hy i hi := h.target y hy i (hs i hi)

namespace Free

variable {ν : State} {v w : Dose} {a b : Site → ℝ} {c : ℝ} {S : Site → Site → Prop}

theorem row.of_le (h : row ν v a c) (hν : IsFreeBoundaryState betaChi ν)
    (hw : w ≤ v) (ha : 0 ≤ a) : row ν w a c := by
  intro i
  let A := w.support ∪ v.support
  have he (z : Dose) (hz : z.support ⊆ A) :
      ∑ j ∈ z.support, edge ν i j * z j * a j = ∑ j ∈ A, edge ν i j * z j * a j :=
    Finsupp.sum_of_support_subset z hz (fun j t => edge ν i j * t * a j)
      (by intro j _; rw [mul_zero, zero_mul])
  refine le_trans ?_ (h i)
  rw [he w Finset.subset_union_left, he v Finset.subset_union_right]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw j) (Threshold.twoPoint_nonneg hν _)) (ha j)

theorem Scale.of_le (h : Scale ν v a b) (hν : IsFreeBoundaryState betaChi ν)
    (hw : w ≤ v) : Scale ν w a b where
  ha := h.ha
  hb := h.hb
  plus := h.plus.of_le hν hw (fun i => (h.ha i).le)
  minus := h.minus.of_le hν hw (fun i => (h.hb i).le)

theorem Separated.of_support (h : Separated ν v a b S) (hs : ∀ i, w i ≠ 0 → v i ≠ 0) :
    Separated ν w a b S where
  bare := h.bare
  split i j k hij hk := h.split i j k hij (hs k hk)

end Free
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
