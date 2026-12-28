module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Primary

/-! # Even and odd coefficients of the residual kernel -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ} {q : ℝ} {a : Space}
    {g k : Space → ℝ}

theorem basis_inner (i j : Fin 3) :
    ⟪basis i, basis j⟫_ℝ = if i = j then 1 else 0 := by
  simp [basis, EuclideanSpace.inner_single_left, PiLp.single_apply]

@[simp] theorem basis_unit (i : Fin 3) : ‖basis i‖ = 1 := by
  have h := basis_inner i i
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h
  nlinarith [norm_nonneg (basis i)]

@[simp] theorem face_unit : ‖face‖ = 1 := by
  have h : ‖basis 0 + basis 1‖ = Real.sqrt 2 := by
    have hsq : ‖basis 0 + basis 1‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, basis_unit, basis_unit, basis_inner]
      norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [face, norm_smul, h, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity)]

theorem Normal.unit (ha : Normal a) : ‖a‖ = 1 := by cases ha <;> simp

theorem Slice.add (hg : Slice q a g) (hk : Slice q a k) : Slice q a (g+k) := by
  obtain ⟨B,hB,hb⟩ := hg.bound
  obtain ⟨C,hC,hc⟩ := hk.bound
  refine ⟨⟨hg.nonneg, fun x hx => (hg.cont _ hx).add (hk.cont _ hx),
    B+C, by positivity, ?_⟩, hg.unit, ?_, ?_⟩
  · intro x hx
    rw [Pi.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hb _ hx) (hc _ hx))
  · intro x
    simp only [Pi.add_apply, hg.even, hk.even]
  · intro n x hx w
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_nonneg (hg.positive n x hx w) (hk.positive n x hx w)

namespace Primary

variable (p : Primary m q W)

theorem entry_slice (ha : Normal a) (A : W) : Slice q a (p.entry a A) :=
  ⟨p.growth A (p.C a A), ha.unit, p.entry_turn ha A, p.gram a ha A⟩

theorem odd_sum (hm : (-1 : ℝ) ^ m = -1) (ha : Normal a) (A : W) :
    p.odd a A = p.entry a A + p.entry a (p.C a A) := by
  funext x
  rw [odd, Pi.add_apply, p.entry_swap ha, hm, neg_one_mul, sub_eq_add_neg]

theorem odd_slice (hm : (-1 : ℝ) ^ m = -1) (ha : Normal a) (A : W) :
    Slice q a (p.odd a A) := by
  rw [p.odd_sum hm ha]
  exact (p.entry_slice ha A).add (p.entry_slice ha _)

theorem odd_pos (hm : (-1 : ℝ) ^ m = -1) {A : W} (hA : A ≠ 0) (i : Fin 3) :
    0 < p.odd (basis i) A (basis i) := by
  have hc : p.C (basis i) A ≠ 0 := by
    intro hz
    have h := p.C_squared (.coord i) A
    rw [hz, map_zero, hm, neg_one_smul] at h
    exact hA (neg_eq_zero.mp h.symm)
  rw [p.odd_sum hm (.coord i), Pi.add_apply]
  exact add_pos (p.entry_pos hA i) (p.entry_pos hc i)

theorem entry_parity {A : W} {d : ℝ} (he : p.C a A = d • A) (x : Space) :
    p.entry a A (-x) = p.entry a A x := by
  simp only [entry, he, map_smul, smul_eq_mul, p.exchange, LinearMap.smul_apply]

theorem aligned_entry {A : W} {d : ℝ} (he : p.C a A = d • A) (x : Space) :
    p.entry a A x = d * p.F x A A := by
  rw [entry, he, map_smul, smul_eq_mul]

end Primary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
