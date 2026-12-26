module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Resolution
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Decomposition

/-! Every nonzero spectral value is positive and has a unique real energy
label. There is no column contribution from the null space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

def value (b E : ℝ) : ℂ := ((b * Real.exp (-E) : ℝ) : ℂ)

theorem value_ne (hb : 0 < b) (E : ℝ) : value b E ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos hb (Real.exp_pos _)).ne'

theorem value_real (b E : ℝ) : conj (value b E) = value b E := Complex.conj_ofReal _

theorem value_injective (hb : 0 < b) : Function.Injective (value b) :=
  Copy.value_injective hb.ne'

theorem re_nonneg (hβ : 0 ≤ β) {z : ℂ} {x : Space N L}
    (hx : x ≠ 0) (he : T N L β x = z • x) : 0 ≤ z.re := by
  have hp := (positive_T N L hβ).re_inner_nonneg_right x
  change 0 ≤ (⟪x,T N L β x⟫_ℂ).re at hp
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K] at hp
  change 0 ≤ (z * (‖x‖ : ℂ)^2).re at hp
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hp
  exact nonneg_of_mul_nonneg_left hp (sq_pos_of_pos (norm_pos_iff.mpr hx))

theorem mem_value (hβ : 0 ≤ β) (hb : 0 < b) {z : ℂ} (hz : z ≠ 0)
    (hr : room N L β z ≠ ⊥) : z ∈ Set.range (value b) := by
  have he := Module.End.hasEigenvalue_iff.mpr hr
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have hc := Complex.conj_eq_iff_re.mp ((Vacuum.symmetric N L β).conj_eigenvalue_eq_self he)
  have hp : 0 < z.re := (re_nonneg hβ hx.2 hx.apply_eq_smul).lt_of_ne (fun e => hz (by
    rw [← hc, ← e, Complex.ofReal_zero]))
  refine ⟨-Real.log (z.re / b),?_⟩
  rw [value, neg_neg, Real.exp_log (div_pos hp hb), mul_div_cancel₀ _ hb.ne', hc]

theorem off_value (hβ : 0 ≤ β) (hb : 0 < b) {z : ℂ} (hz : z ∉ Set.range (value b))
    (x : room N L β z) : Vacuum.smooth N L β x.val = 0 := by
  apply Vacuum.lift_injective N L
  have he : T N L β x.val = z • x.val := Module.End.mem_eigenspace_iff.mp x.property
  rw [map_zero, ← Vacuum.T_apply, he]
  by_cases h : z = 0
  · subst z
    rw [zero_smul]
  have hr : room N L β z = ⊥ := by_contra fun hn => hz (mem_value hβ hb h hn)
  have hx : x.val = 0 := hr.le x.property
  rw [hx, smul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
