module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Bound
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A polynomial majorant in the disk coordinate, with separate real
and imaginary parts. Its real diameter values do not see the imaginary
polynomial. The opposite edge sees precisely the desired height weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Set Complex Polynomial UniqueCFT.Modular.Borchers
open scoped Real ComplexConjugate

def model (a b : ℝ) (p q : ℝ[X]) (z : ℂ) :=
  (a : ℂ) + b * z + z ^ 2 * aeval z p + I * aeval z q

def majorant (a b : ℝ) (p q : ℝ[X]) (z : ℂ) := model a b p q (disk z)

variable {p q k : ℝ[X]}

theorem disk_upper (t : ℝ) : disk ((t : ℂ) + π * I) = conj (rim (ratio t)) := by
  rw [← disk_rim, disk, disk, map_div₀, map_sub, map_add, map_one, ← Complex.exp_conj]
  simp [sub_eq_add_neg, map_ofNat]

theorem base_mem (t : ℝ) : base t ∈ Icc (-1 : ℝ) 1 := by
  have h := disk_norm (z := t) (by simp [Real.pi_pos.le])
  rw [disk_base, norm_real, Real.norm_eq_abs] at h
  exact abs_le.mp h

theorem model_diff (a b : ℝ) (p q : ℝ[X]) : Differentiable ℂ (model a b p q) := by
  have hp : Differentiable ℂ (fun z : ℂ => aeval z p) := fun z => (p.hasDerivAt_aeval z).differentiableAt
  have hq : Differentiable ℂ (fun z : ℂ => aeval z q) := fun z => (q.hasDerivAt_aeval z).differentiableAt
  exact (((differentiable_const _).add (differentiable_id.const_mul _)).add
    ((differentiable_id.pow 2).mul hp)).add (hq.const_mul _)

theorem majorant_bounded (a b : ℝ) (p q : ℝ[X]) : Half.Bounded (majorant a b p q) := by
  have hv (z : ℂ) (hz : z ∈ strip) : |z.im| ≤ π := (abs_of_nonneg hz.1).trans_le hz.2
  have hd (z : ℂ) (hz : z ∈ strip) : DifferentiableAt ℂ (majorant a b p q) z :=
    (model_diff a b p q _).comp z (disk_diff (hv z hz))
  obtain ⟨B, hp, hb⟩ := ((isCompact_closedBall (0 : ℂ) 1).image
    (model_diff a b p q).continuous).isBounded.exists_pos_norm_lt
  exact ⟨fun z hz => (hd z (punctured_le (interior_le hz))).differentiableWithinAt,
    fun z hz => (hd z hz).continuousAt.continuousWithinAt, B, hp,
    fun z hz => (hb _ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (disk_norm (hv z hz))))).le⟩

theorem majorant_deriv (a b : ℝ) (p q : ℝ[X]) :
    HasDerivAt (fun t : ℝ => majorant a b p q t)
      (((b : ℂ) + I * q.coeff 1) * (1 / 4)) 0 := by
  have hd : HasDerivAt (model a b p q) ((b : ℂ) + I * q.coeff 1) 0 := by
    have hu := hasDerivAt_id' (0 : ℂ)
    have h := (((hu.const_mul (b : ℂ)).const_add (a : ℂ)).add
      ((hu.pow 2).mul (p.hasDerivAt_aeval (0 : ℂ)))).add
      ((q.hasDerivAt_aeval (0 : ℂ)).const_mul I)
    simpa [model, ← coeff_zero_eq_aeval_zero', coeff_derivative] using! h
  apply HasDerivAt.comp_ofReal
  rw [ofReal_zero]
  exact (show HasDerivAt (model a b p q) _ (disk 0) by rwa [disk_zero]).comp 0 disk_deriv

theorem majorant_zero (a b : ℝ) (p q : ℝ[X]) : (majorant a b p q 0).re = a := by
  simp [majorant, model, ← coeff_zero_eq_aeval_zero']

theorem majorant_base (a b : ℝ) (p q : ℝ[X]) (t : ℝ) :
    (majorant a b p q t).re = a + b * base t + base t ^ 2 * p.eval (base t) := by
  change ((a : ℂ) + b * disk t + disk t ^ 2 * aeval (disk t) p + tilt q t).re = _
  rw [add_re, tilt_base, add_zero, disk_base, show aeval (base t : ℂ) p =
    ((p.eval (base t) : ℝ) : ℂ) from aeval_algebraMap_apply_eq_algebraMap_eval _ _]
  norm_cast

theorem majorant_rim (a b : ℝ) (p : ℝ[X]) (h : Represents k q) (t : ℝ) :
    (majorant a b p q (t + π * I)).re =
      a + b * (1 - 2 * ratio t) + ((rim (ratio t)) ^ 2 * aeval (rim (ratio t)) p).re -
        height (ratio t) * k.eval (ratio t) := by
  let r := ratio t
  have hh := h.2 r (Ioo_subset_Icc_self (ratio_mem t))
  rw [majorant, model, disk_upper, aeval_conj, aeval_conj, ← map_pow, ← map_mul]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, conj_re, conj_im, I_re, I_im, zero_mul,
    one_mul, rim_re, sub_zero]
  dsimp [r] at hh
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
