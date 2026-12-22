module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Residue
public import Mathlib.Analysis.Complex.AbsMax

/-! The fourth reciprocal root sum controls a zero-free disk for the original line. The boundary factor cancels both real intersections of the circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

open scoped ComplexConjugate

theorem read_real (p : ℝ[X]) (t : ℝ) : read p t = (↑(p.eval t) : ℂ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) t p

theorem read_zero (p : ℝ[X]) : read p 0 = (p.coeff 0:ℂ) :=
  (coeff_zero_eq_aeval_zero' (A := ℂ) p).symm

theorem read_diff (p : ℝ[X]) : Differentiable ℂ (read p) := fun z =>
  (p.hasDerivAt_aeval z).differentiableAt

theorem zero_free (hs : p.Splits) (h0 : p.eval 0 = 1) (hr : 0 < R)
    (hR : powerSum p.coeff 3 < R⁻¹^4) (hz : ‖z‖ ≤ R) : read p z ≠ 0 := by
  have hp : p ≠ 0 := fun he => by simp [he] at h0
  intro he
  have hi := (splits_iff_complex_roots hp).mp hs z he
  obtain ⟨a,rfl⟩ : ∃ a : ℝ, (a:ℂ) = z := ⟨z.re,Complex.ext rfl hi.symm⟩
  rw [read_real,Complex.ofReal_eq_zero] at he
  have ha : a ≠ 0 := fun h => by rw [h,h0] at he;exact one_ne_zero he
  rw [Complex.norm_real,Real.norm_eq_abs] at hz
  apply hR.not_ge
  refine le_trans ?_ (Pole.root_bound hs h0 (show p.IsRoot a from he))
  rw [← (by decide : Even 4).pow_abs a⁻¹,abs_inv]
  exact pow_le_pow_left₀ (by positivity) ((inv_anti₀ (abs_pos.mpr ha) hz)) _

def cap (R : ℝ) (z : ℂ) := ((R:ℂ)^2-z^2)/(R:ℂ)^2

theorem cap_norm (hR : 0 < R) (hz : ‖z‖ = R) : ‖cap R z‖ = 2/R*|z.im| := by
  have hc : z-conj z = 2*(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [cap,norm_div,norm_sub_rev,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    ← hz,← Complex.mul_conj',sq,← mul_sub,norm_mul,hc,norm_mul,norm_mul,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,hz]
  field_simp

theorem cap_one (hR : 0 < R) : 1 ≤ ‖cap R Complex.I‖ := by
  rw [cap,Complex.I_sq,sub_neg_eq_add,norm_div,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact (one_le_div (by positivity)).mpr (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
