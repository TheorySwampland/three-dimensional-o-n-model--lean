module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace

/-! # Finite matrix sampling under an explicit pressure normalization -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Normalize a finite transfer by an upper bound on its pressure per step. -/
def scale (A : Matrix I I ℂ) (a : ℝ) : Matrix I I ℂ :=
  (Real.exp (-a) : ℂ) • A

omit [Fintype I] [DecidableEq I] in
theorem scale_pos {A : Matrix I I ℂ} (h : A.PosSemidef) (a : ℝ) :
    (scale A a).PosSemidef :=
  h.smul (Complex.zero_le_real.mpr (Real.exp_pos _).le)

theorem scale_trace (A : Matrix I I ℂ) (a : ℝ) (r : ℕ) :
    ((scale A a ^ r).trace).re = (A^r).trace.re / Real.exp (r*a) := by
  rw [scale,smul_pow,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,← Real.exp_natCast_mul,mul_neg,Real.exp_neg,mul_comm,div_eq_mul_inv]

theorem scale_trace_le {A : Matrix I I ℂ} {a : ℝ} {r : ℕ}
    (h : (A^r).trace.re ≤ Real.exp (r*a)) :
    ((scale A a ^ r).trace).re ≤ 1 := by
  rw [scale_trace]
  exact (div_le_one (Real.exp_pos _)).mpr h

theorem scale_norm_le {A : Matrix I I ℂ} (hA : A.PosSemidef) {a : ℝ} {r : ℕ}
    (hr : 0 < r) (h : (A^r).trace.re ≤ Real.exp (r*a)) :
    ‖scale A a‖ ≤ 1 := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hr.ne').mp ?_
  rw [one_pow]
  exact (Spectrum.trace_pow_lower (scale_pos hA a) hr).trans (scale_trace_le h)

theorem trace_euclidean (A : Matrix I I ℂ) :
    LinearMap.trace ℂ _ (toEuclideanCLM (n := I) (𝕜 := ℂ) A).toLinearMap = A.trace := by
  rw [coe_toEuclideanCLM_eq_toEuclideanLin,toEuclideanLin_eq_toLin_orthonormal,
    trace_toLin_eq]

theorem samples_of_matrix (A : Matrix I I ℂ) (hp : A.PosSemidef) (hA : ‖A‖ ≤ 1)
    (X Y : Matrix I I ℂ) (w : ℂ) (b c d r : ℕ)
    {n : ℕ} {B q R : ℝ} (hR : 0 < R) (hn : n ≤ q*R)
    (hb : r + d*R ≤ b) (hc : d*R ≤ c)
    (ht : (A^r).trace.re ≤ 1) (hB : ‖w‖ * (‖X‖ * ‖Y‖) ≤ B)
    {f : ℤ → ℂ} (hf : ∀ j : ℤ, j.natAbs ≤ n → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧
      (k:ℤ) = b+d*j ∧ (l:ℤ) = c-d*j ∧
      f j = w * Matrix.trace (A^k * (X * (A^l * Y)))) : Samples n B q f := by
  let T := toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hpos : (T A).IsPositive := by
    rw [← ContinuousLinearMap.isPositive_toLinearMap_iff,coe_toEuclideanCLM_eq_toEuclideanLin,
      isPositive_toEuclideanLin_iff]
    exact hp
  refine samples_of_trace (T A) hpos hA (T X) (T Y) w b c d r hR hn hb hc ?_ ?_
  · rw [← map_pow,trace_euclidean]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht) (norm_nonneg _)).trans hB
  · intro j hj
    obtain ⟨k,l,hk,hl,he,hg,hf'⟩ := hf j hj
    refine ⟨k,l,hk,hl,he,hg,?_⟩
    rw [← map_pow,← map_pow,← map_mul,← map_mul,← map_mul,trace_euclidean,hf']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
