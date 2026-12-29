module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Test.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Reverse
import Mathlib.Tactic.Linarith

/-! # A weighted finite difference in logarithmic time

All four terms use the same compact test. The enlarged time band
is used only for changing the origin of integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real
open Potential (band)
open Potential.Radial (test test_range)

variable {a : ℕ} {j g f : ℝ → ℝ} {l p e : ℝ}

theorem signed_eq (hi : IntegrableOn g (band (a+1))) (hf : IntegrableOn f (band (a+1))) :
    Potential.Radial.signed a g f = pair a g - pair a f := by
  rw [pair,pair,← integral_sub (pair_integrable a hi) (pair_integrable a hf)]
  exact integral_congr_ae (.of_forall fun _ => mul_sub ..)

theorem pair_bound (hi : IntegrableOn g (band (a+2))) :
    |pair a g| ≤ ∫ s in band (a+2), |g s| := by
  have he := pair_move a g (d := 0) (by norm_num)
  simp only [add_zero,sub_zero] at he
  rw [he,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi.abs (.of_forall fun s => ?_)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (test_range _ _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (test_range _ _).2

theorem weighted (hj : IntegrableOn j (band (a+2))) (hg : IntegrableOn g (band (a+1)))
    (hf : IntegrableOn f (band (a+1))) (hl : |l| ≤ 1) (he : 0 ≤ e)
    (h : ∀ s, j (s+l) - j s + π*g s ≤ p*f s + e) :
    pair a (fun s => j (s+l)) - pair a j + π * pair a g ≤
      p * pair a f + volume.real (band (a+1))*e := by
  have hi := pair_integrable a (translate_mass hl hj).1
  have ht : IntegrableOn j (band (a+1)) := by
    simpa only [add_zero] using (translate_mass (by norm_num : |(0:ℝ)| ≤ 1) hj).1
  have ho := pair_integrable a ht
  have hd := (pair_integrable a hg).const_mul π
  have hb := (pair_integrable a hf).const_mul p
  have hc : IntegrableOn (fun _ => e) (band (a+1)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hh := integral_mono ((hi.sub ho).add hd) (hb.add hc) (fun s => by
    change test a s * j (s+l) - test a s * j s + π*(test a s * g s) ≤
      p*(test a s*f s) + e
    linarith only [mul_le_mul_of_nonneg_left (h s) (test_range a s).1,
      mul_le_of_le_one_left he (test_range a s).2])
  rw [integral_add' (hi.sub ho) hd,integral_sub' hi ho,integral_add' hb hc,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
