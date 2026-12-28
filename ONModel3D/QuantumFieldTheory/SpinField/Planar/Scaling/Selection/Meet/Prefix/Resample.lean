module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Separation

/-! Interpreting the local test by conditional resampling of a
second true history, including all zero denominator cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

namespace Reading

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} (V : Reading T) (p : Law Ω)

/-- Draw a full path x, then a fresh path y given the local prior of
x. The result has two unconditioned marginals equal to the true law. -/
def shuffle (i : ℕ) (x y : Ω) :=
  if V.old i y = V.old i x then p.prob x * p.prob y /
    collect (V.old i) p.prob (V.old i x) else 0

theorem shuffle_nonneg (i : ℕ) (x y : Ω) : 0 ≤ V.shuffle p i x y := by
  unfold shuffle
  split
  · exact div_nonneg (mul_nonneg (p.nonneg x) (p.nonneg y)) (collect_nonneg _ _ _)
  · exact le_rfl

theorem shuffle_symm (i : ℕ) (x y : Ω) : V.shuffle p i x y = V.shuffle p i y x := by
  unfold shuffle
  by_cases he : V.old i y = V.old i x
  · rw [he, mul_comm]
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]

theorem shuffle_first (i : ℕ) (x : Ω) : ∑ y, V.shuffle p i x y = p.prob x := by
  unfold shuffle
  rw [← sum_filter]
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  let m := collect (V.old i) p.prob (V.old i x)
  change p.prob x * m * m⁻¹ = p.prob x
  have hb : p.prob x ≤ m := single_le_sum (f := p.prob) (s := univ.filter
    fun y => V.old i y = V.old i x) (fun z _ => p.nonneg z) (mem_filter.mpr ⟨mem_univ x,rfl⟩)
  by_cases h : m = 0
  · rw [h,mul_zero,zero_mul]
    exact le_antisymm (p.nonneg _) (hb.trans_eq h)
  rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem shuffle_second (i : ℕ) (y : Ω) : ∑ x, V.shuffle p i x y = p.prob y := by
  simp_rw [fun x => V.shuffle_symm p i x y]
  exact V.shuffle_first p i y

theorem shuffled (i : ℕ) (φ : T.Key i → V.New i → ℝ) (x : Ω) :
    p.prob x * V.conditional p i φ (T.key i x) =
      ∑ y, V.shuffle p i x y * φ (T.key i x) (V.joint i y) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := values (V.joint i)) (g := V.joint i)
    (fun y _ => attained _ y)]
  rw [conditional, sum_filter, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have he (y : Ω) (hy : y ∈ univ.filter fun z => V.joint i z = u) :
      V.old i y = V.previous i u := by
    rw [← (mem_filter.mp hy).2]
    exact (congrFun (V.compatible i) y).symm
  have hd : V.before i (T.key i x) = V.old i x := rfl
  rw [hd]
  by_cases h : V.previous i u = V.old i x
  · rw [ite_eq_left h, collect, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
      mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    rw [shuffle, he y hy, ite_eq_left h, (mem_filter.mp hy).2, div_eq_mul_inv]
  · rw [ite_eq_right h, mul_zero]
    symm
    exact sum_eq_zero fun y hy => by rw [shuffle, he y hy, ite_eq_right h, zero_mul]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
