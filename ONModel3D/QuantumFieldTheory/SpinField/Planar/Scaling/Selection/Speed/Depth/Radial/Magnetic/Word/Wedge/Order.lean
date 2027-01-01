module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Wedge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each perturbation of a two-copy transition has vanishing constant term. Only the lower orders of the incoming antisymmetric product can contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

def lower (n : ℕ) (r : ℝ) (v : Direction) :=
  ∑ i ∈ range n, |coeff i v| * |r|^i

theorem lower_succ (n : ℕ) (r : ℝ) (v : Direction) :
    lower (n+1) r v = testNorm n r v := by
  simp only [lower,testNorm,radius_eq,realNorm_eq]

theorem lower_nonneg (n : ℕ) (r : ℝ) (v : Direction) :
    0 ≤ lower n r v :=
  sum_nonneg fun _ _ => by positivity

theorem order_loss (hu : coeff 0 u = 0) (k : ℕ) (r : ℝ) (v : Direction) :
    testNorm k r (u*v) ≤ testNorm k r u * lower k r v := by
  let w : Direction := PowerSeries.mk fun i => if i < k then coeff i v else 0
  have hw : testNorm k r w = lower k r v := by
    rw [testNorm,radius_eq,sum_range_succ]
    simp only [w,coeff_mk,lt_self_iff_false,ite_false,map_zero,zero_mul,add_zero]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi),realNorm_eq]
  have he : testNorm k r (u*v) = testNorm k r (u*w) := by
    rw [testNorm,radius_eq,radius_eq]
    refine sum_congr rfl fun d hd => ?_
    have hx : coeff d (u*v) = coeff d (u*w) := by
      rw [coeff_mul,coeff_mul]
      refine sum_congr rfl fun a ha => ?_
      have hs := mem_antidiagonal.mp ha
      have hl := mem_range.mp hd
      by_cases hb : a.1 = 0
      · rw [hb,hu,zero_mul,zero_mul]
      unfold w
      rw [coeff_mk,ite_eq_left (by omega : a.2 < k)]
    rw [hx]
  rw [he,← hw]
  exact map_mul_le_mul _ _ _

theorem ratio_zero {a b : Direction} (ha : coeff 0 a = 1) (hb : coeff 0 b = 1)
    (k : ℕ) (r δ : ℝ) : coeff 0 (ratio k r δ a b) = 1 := by
  have h := congrArg (coeff 0) (ratio_eq (k := k) (r := r) (δ := δ) (v := a) hb)
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
    clip_zero hb,one_mul,clip_zero ha,← coeff_zero_eq_constantCoeff_apply] at h
  exact h

theorem adjust (Q : Model Ω) (T : Kernel Ω J) (P : Kernel Ω I)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (h : n ≤ k)
    (x y : J) (i j : I) (w : Direction) :
    let a := Q.adjustment T P k r δ x i
    let b := Q.adjustment T P k r δ y j
    testNorm n r ((a*b-1)*w) ≤ 10*lower n r w := by
  intro a b
  have ha : coeff 0 a = 1 := ratio_zero (Q.density_zero _) (Q.density_zero _) _ _ _
  have hb : coeff 0 b = 1 := ratio_zero (Q.density_zero _) (Q.density_zero _) _ _ _
  have he : coeff 0 (a*b-1) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_sub,map_mul,map_one,
      ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,ha,hb,one_mul,sub_self]
  have hm (u : Direction) : testNorm n r u ≤ testNorm k r u := by
    rw [testNorm,radius_eq,radius_eq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
      (fun _ _ _ => mul_nonneg (apply_nonneg _ _) (by positivity))
  refine (order_loss he n r w).trans (mul_le_mul_of_nonneg_right ?_ (lower_nonneg ..))
  have h₁ : testNorm k r a ≤ 3 := ratio_bound hd hu (Q.density_zero _)
  have h₂ : testNorm k r b ≤ 3 := ratio_bound hd hu (Q.density_zero _)
  exact (hm _).trans ((map_sub_le_add _ _ _).trans ((add_le_add
    ((map_mul_le_mul _ _ _).trans (mul_le_mul h₁ h₂ (apply_nonneg _ _) (by norm_num)))
    (test_one _ _).le).trans (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
