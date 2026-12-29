module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Test.Definition
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! An exact change of origin moves the entire translation onto the test.
The derivative has a global bound by compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real
open scoped Topology
open Potential (band)
open Potential.Radial (test test_smooth test_compact test_support test_range)

variable {f : ℝ → ℝ} {a : ℕ} {d : ℝ}

theorem band_move (hd : |d| ≤ 1) {s : ℝ} (hs : s ∈ band (a+1)) : s+d ∈ band (a+2) := by
  simp only [band,mem_Icc,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hs ⊢
  constructor <;> linarith only [hs.1,hs.2,(abs_le.mp hd).1,(abs_le.mp hd).2]

theorem translate_mass (hd : |d| ≤ 1) (hi : IntegrableOn f (band (a+2))) :
    IntegrableOn (fun s => f (s+d)) (band (a+1)) ∧
    (∫ s in band (a+1), |f (s+d)|) ≤ ∫ s in band (a+2), |f s| := by
  let F := (band (a+2)).indicator f
  have hn : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr hi
  have hs : Integrable (fun s => F (s+d)) :=
    (measurePreserving_add_right volume d).integrable_comp_of_integrable hn
  have he (s : ℝ) (h : s ∈ band (a+1)) : F (s+d) = f (s+d) :=
    indicator_of_mem (band_move hd h) _
  refine ⟨hs.integrableOn.congr ?_,?_⟩
  · exact (ae_restrict_mem measurableSet_Icc).mono he
  have hu := setIntegral_le_integral (s := band (a+1)) hs.abs
    (.of_forall fun _ => abs_nonneg _)
  refine (setIntegral_congr_fun measurableSet_Icc
    (show EqOn (fun s => |f (s+d)|) (fun s => |F (s+d)|) (band (a+1)) from
      fun s h => (congrArg abs (he s h)).symm)).le.trans (hu.trans_eq ?_)
  rw [integral_add_right_eq_self (fun s => |F s|) d,← integral_indicator (show MeasurableSet (band (a+2)) from measurableSet_Icc)]
  apply integral_congr_ae
  exact .of_forall fun s => by by_cases h : s ∈ band (a+2) <;> simp [F,h]

theorem pair_move (a : ℕ) (f : ℝ → ℝ) (hd : |d| ≤ 1) :
    pair a (fun s => f (s+d)) = ∫ u in band (a+2), test a (u-d) * f u := by
  have h₁ (x : ℝ) (hx : x ∉ band (a+1)) : test a x * f (x+d) = 0 :=
    mul_eq_zero_of_left (not_ne_iff.mp (mt (@test_support a x) hx)) _
  have h₂ (x : ℝ) (hx : x ∉ band (a+2)) : test a (x-d) * f x = 0 := by
    refine mul_eq_zero_of_left (not_ne_iff.mp fun h => hx ?_) _
    simpa only [sub_add_cancel] using band_move hd (test_support a h)
  rw [pair,setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂,
    ← integral_add_right_eq_self (fun u => test a (u-d) * f u) d]
  simp only [add_sub_cancel_right]

theorem pair_integrable (a : ℕ) (hi : IntegrableOn f (band (a+1))) :
    IntegrableOn (fun s => test a s * f s) (band (a+1)) :=
  IntegrableOn.continuousOn_mul (test_smooth a).continuous.continuousOn hi isCompact_Icc

theorem shift (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (d : ℝ), |d| ≤ 1 → IntegrableOn f (band (a+2)) →
      |pair a (fun s => f (s+d)) - pair a f| ≤ C * |d| * (∫ s in band (a+2), |f s|) := by
  have hd := test_smooth a
  obtain ⟨C,hC⟩ := (test_compact a).deriv.exists_bound_of_continuous (hd.continuous_deriv le_rfl)
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro f d h hi
  have hI : IntegrableOn (fun s => test a (s-d) * f s) (band (a+2)) :=
    IntegrableOn.continuousOn_mul
      (hd.continuous.comp (continuous_id.sub (continuous_const (y := d)))).continuousOn hi isCompact_Icc
  have hJ := IntegrableOn.continuousOn_mul hd.continuous.continuousOn hi isCompact_Icc
  have he : pair a f = ∫ u in band (a+2), test a u * f u := by
    simpa only [add_zero,sub_zero] using pair_move a f (d := 0) (by norm_num)
  rw [pair_move a f h,he,← integral_sub hI hJ,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul _) (.of_forall fun s => ?_)
  rw [← sub_mul,norm_mul,Real.norm_eq_abs (f s)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hm := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => ((hd.differentiable one_ne_zero) u).hasDerivAt.hasDerivWithinAt)
    (fun u _ => hC u) (mem_univ s) (mem_univ (s-d))
  rw [show s-d-s = -d by abel,norm_neg,Real.norm_eq_abs d] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
