module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Divergence
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef

/-! The twist response of a stationary state vanishes when its symbols are
regular, positive and conserved and the absolute sums of the normal kernels
over the planes at height `t` are `o(1/t)`. Conservation bounds the normal
symbols at large normal momentum, the plane sums carry this bound to all small
momenta, and positivity controls the mixed symbols. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory Vanish
open scoped InnerProductSpace Topology ComplexOrder

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ}

namespace Vanish

theorem mem_interior_zone {k : Momentum} (hk : ∀ j, |k j| ≤ 1) : k ∈ interior zone := by
  change k ∈ interior (Ward.cube 3)
  rw [Ward.interior_cube]
  intro j _
  have h := abs_le.mp (hk j)
  have hp := Real.two_le_pi
  constructor <;> linarith

/-- The normal twist kernel of a stationary state is even. -/
theorem twist_neg (hν : IsTranslationInvariant ν) (i : Fin 3) (x : Site) :
    twist β ν T T i i (-x) = twist β ν T T i i x := by
  rw [Ward.twist_swap hν, neg_neg]

/-- Conservation bounds a normal symbol by the ratio of the transverse to the
normal momentum. -/
theorem conserved_decay {C : ℝ} {k : Momentum} (hk : ∀ j, |k j| ≤ 1) {G : Fin 3 → ℂ}
    (hC : ∀ j, ‖G j‖ ≤ C) (hc : ∑ j, (Real.sin (k j / 2) : ℂ) * G j = 0) (i : Fin 3) :
    |k i| * ‖G i‖ ≤ 2 * C * ∑ j ∈ Finset.univ.erase i, |k j| := by
  have hp := Real.pi_pos
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC i)
  have hs : ‖(Real.sin (k i / 2) : ℂ) * G i‖ ≤ (∑ j ∈ Finset.univ.erase i, |k j|) / 2 * C := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_zero_iff_eq_neg] at hc
    rw [hc, norm_neg, Finset.sum_div, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (Real.abs_sin_le_abs.trans_eq ?_) (hC j) (norm_nonneg _) (by positivity)
    rw [abs_div, abs_two]
  have hl : |k i| / Real.pi ≤ |Real.sin (k i / 2)| := by
    refine le_trans (le_of_eq ?_) (Real.mul_abs_le_abs_sin (x := k i / 2) ?_)
    · rw [abs_div, abs_two]
      ring
    · rw [abs_div, abs_two]
      linarith [hk i, Real.two_le_pi]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hs
  have h := (mul_le_mul_of_nonneg_right hl (norm_nonneg (G i))).trans hs
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h
  refine h.trans ?_
  have h₀ : 0 ≤ (∑ j ∈ Finset.univ.erase i, |k j|) * C := by positivity
  have := mul_le_mul_of_nonneg_left Real.pi_le_four h₀
  linarith

/-- The entries of a positive matrix are bounded by its diagonal. -/
theorem norm_sq_le_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (h : M.PosSemidef) (i j : Fin 3) :
    ‖M i j‖ ^ 2 ≤ ‖M i i‖ * ‖M j j‖ := by
  have hd := (h.submatrix ![i, j]).det_nonneg
  have hs : M j i = starRingEnd ℂ (M i j) := (h.isHermitian.apply j i).symm
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hs,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at hd
  rw [← norm_mul]
  refine le_trans ?_ (Complex.re_le_norm _)
  have := (Complex.le_def.mp hd).1
  rwa [Complex.zero_re, Complex.sub_re, Complex.ofReal_re, sub_nonneg] at this

end Vanish

/-- Every twist symbol tends to zero at zero momentum. -/
theorem tendsto_twist_zero {a : Fin 3 → ℕ → ℝ} (hν : IsTranslationInvariant ν)
    (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j))
    (hr : ∀ i j, IsScaleRegular 0 (F i j))
    (hp : ∀ k ∈ interior zone, k ≠ 0 → (Matrix.of fun i j => F i j k).PosSemidef)
    (hc : ∀ k ∈ interior zone, k ≠ 0 → ∀ j, ∑ i, (Real.sin (k i / 2) : ℂ) * F i j k = 0)
    (ha : ∀ i, ∀ t : ℕ, 1 ≤ t → ∀ s : Finset Site, (∀ x ∈ s, x i = t) →
      ∑ x ∈ s, |twist β ν T T i i x| ≤ a i t)
    (hl : ∀ i, Tendsto (fun t : ℕ => t * a i t) atTop (𝓝 0)) (i j : Fin 3) :
    Tendsto (F i j) (𝓝[≠] 0) (𝓝 0) := by
  have hd (i : Fin 3) : Tendsto (F i i) (𝓝[≠] 0) (𝓝 0) := by
    choose C hC using fun j => (hr j i).bound
    have hC' (j : Fin 3) (k : Momentum) (hk : k ∈ zone) (h₀ : k ≠ 0) : ‖F j i k‖ ≤ ∑ l, |C l| := by
      have h := hC j k hk h₀
      rw [pow_zero, one_mul] at h
      exact (h.trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have hm : midpoint i i = 0 := by
      funext l
      simp [midpoint]
    refine tendsto_diagonal (A := 2 * ∑ l, |C l|) (hm ▸ hF i i) (hr i i)
      ⟨twist_neg hν i, ha i⟩ (hl i) (by positivity) fun k h₀ hk => ?_
    have hz := mem_interior_zone hk
    exact conserved_decay hk (G := fun j => F j i k)
      (fun j => hC' j k (interior_subset hz) h₀) (hc k hz h₀ i) i
  have hs : Tendsto (fun k => √(‖F i i k‖ * ‖F j j k‖)) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hd i).norm.mul (hd j).norm).sqrt
    simpa using this
  refine squeeze_zero_norm' ?_ hs
  have hz : ∀ᶠ k : Momentum in 𝓝[≠] 0, k ∈ interior zone :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds (mem_interior_zone (by simp)))
  filter_upwards [hz, self_mem_nhdsWithin] with k hk h₀
  exact Real.le_sqrt_of_sq_le (norm_sq_le_of_posSemidef (hp k hk h₀) i j)

/-- The twist response is zero. The generator is arbitrary, and no property of
the state beyond stationarity enters apart from the stated ones. -/
theorem hasResponse_zero {a : Fin 3 → ℕ → ℝ} (hν : IsTranslationInvariant ν)
    (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j))
    (hr : ∀ i j, IsScaleRegular 0 (F i j))
    (hp : ∀ k ∈ interior zone, k ≠ 0 → (Matrix.of fun i j => F i j k).PosSemidef)
    (hc : ∀ k ∈ interior zone, k ≠ 0 → ∀ j, ∑ i, (Real.sin (k i / 2) : ℂ) * F i j k = 0)
    (ha : ∀ i, ∀ t : ℕ, 1 ≤ t → ∀ s : Finset Site, (∀ x ∈ s, x i = t) →
      ∑ x ∈ s, |twist β ν T T i i x| ≤ a i t)
    (hl : ∀ i, Tendsto (fun t : ℕ => t * a i t) atTop (𝓝 0)) : HasResponse β ν T T 0 := by
  refine fun i j => ⟨F i j, hF i j, ?_⟩
  simpa only [zero_mul, Complex.ofReal_zero, sub_zero] using
    tendsto_twist_zero hν hF hr hp hc ha hl i j

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
