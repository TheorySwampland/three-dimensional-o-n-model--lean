module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Cubic
public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Definition

/-! The three directional moments coincide by cubic symmetry. Thus the
Euclidean second moment is three times the one-axis moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal

open Stiffness.Slab (fieldKernel fieldKernel_moment)

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}
  (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)

include hN hij hβ hh

theorem axis (k : Fin 3) :
    (Summable fun x : Site => (x k : ℝ)^2 * fieldKernel β i j h x) ∧
    (∑' x : Site, (x k : ℝ)^2 * fieldKernel β i j h x) =
      ∑' x : Site, (x 0 : ℝ)^2 * fieldKernel β i j h x := by
  let π : Site ≃ Site := Equiv.arrowCongr (Equiv.swap 0 k) (Equiv.refl ℤ)
  have he (x : Site) : (π x 0 : ℝ)^2 * fieldKernel β i j h (π x) =
      (x k : ℝ)^2 * fieldKernel β i j h x := by
    change (x (Equiv.swap 0 k 0) : ℝ)^2 * fieldKernel β i j h (x ∘ Equiv.swap 0 k) = _
    rw [Equiv.swap_apply_left, Kernel.cubic hN hij hβ hh]
  exact ⟨((fieldKernel_moment hN hij hβ hh).2.comp_injective π.injective).congr he,
    (tsum_congr (fun x => (he x).symm)).trans (π.tsum_eq (fun x : Site => (x 0 : ℝ)^2 * fieldKernel β i j h x))⟩

theorem euclidean :
    (Summable fun x : Site => (∑ k, (x k : ℝ)^2) * fieldKernel β i j h x) ∧
    (∑' x : Site, (∑ k, (x k : ℝ)^2) * fieldKernel β i j h x) =
      3 * ∑' x : Site, (x 0 : ℝ)^2 * fieldKernel β i j h x := by
  simp only [Finset.sum_mul]
  refine ⟨summable_sum fun k _ => (axis hN hij hβ hh k).1, ?_⟩
  rw [Summable.tsum_finsetSum fun k _ => (axis hN hij hβ hh k).1]
  simp only [(axis hN hij hβ hh _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

theorem load_le : Moment.load β i j h / 6 ≤ Stiffness.Slab.fieldStiffness β i j h := by
  unfold Moment.load Moment.radial Stiffness.Slab.fieldStiffness
  linarith only [mul_le_mul_of_nonneg_left (Kernel.moment_le hN hij hβ hh) (sq_nonneg h)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal
end
