module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! Exchange the label at t against the auxiliary background. The
first column keeps only x, while the second column keeps both remote
labels. The four receivers are counted with their multiplicities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision
open Fusion.Estimate.Triple (background first word)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Bridge.Arm (labels_cons labels_nil legSum_cons legSum_nil)

variable {ν : State} {x t u v y z w p : Site} {K a b d m L : ℝ}

private theorem exchange_sum (hν : IsFreeBoundaryState betaChi ν) (x t u v y z w p : Site) :
    Dipole.corr ν (Mark.triple x t u v y z w) * Dipole.corr ν (background x y w p) ≤
      first ν x u v y z w w * second ν x t y w p w +
      (first ν x u v y z w y * second ν x t y w p y +
      (first ν x u v y z w u * second ν x t y w p u +
       first ν x u v y z w p * second ν x t y w p p)) := by
  have he (s : Site) : Mark.triple x t u v y z w * evaluation s / evaluation t =
      word x u v y z w * evaluation s / evaluation x := by
    apply Additive.ofMul.injective
    simp only [Mark.triple, word, ofMul_div, ofMul_mul, ofMul_pow]
    abel
  have h := Dipole.corr_leg hν (Mark.triple x t u v y z w) (background x y w p)
    t [z,z,v] [w,y,u,p] (by
      simp only [Mark.triple, background, labels_cons, labels_nil, mul_one]
      apply Additive.ofMul.injective
      simp only [ofMul_div, ofMul_mul, ofMul_pow]
      abel)
  simp only [legSum_cons, legSum_nil, add_zero, he] at h
  exact h

theorem total (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hm : 0 < m) (hL : 0 < L)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (hprice : b*d ≤ m)
    (hl : a*d/(2*K) ≤ Dipole.corr ν (background x y w p))
    (h₁ : (∀ s ∈ [w,y], first ν x u v y z w s ≤ C * (K*a) * d * m^2) ∧
      first ν x u v y z w u ≤ C * (K*a) * m^3 ∧
      first ν x u v y z w p ≤ C * (K*a) * d * m^3)
    (h₂ : (∀ s ∈ [w,y], second ν x t y w p s ≤ D * (L*b*d + L*m)) ∧
      second ν x t y w p u ≤ D * L * d ∧
      second ν x t y w p p ≤ D * L) :
    Dipole.corr ν (Mark.triple x t u v y z w) ≤ 12 * K^2 * C * D * L * m^3 := by
  have hs : L*b*d ≤ L*m := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprice hL.le
  have hw (s : Site) (ht : s ∈ [w,y]) :
      first ν x u v y z w s * second ν x t y w p s ≤
        C * (K*a) * d * m^2 * (D * (L*m + L*m)) := by
    refine (mul_le_mul_of_nonneg_left (h₂.1 s ht)
      (show 0 ≤ first ν x u v y z w s from Dipole.corr_nonneg hν _)).trans ?_
    exact mul_le_mul (h₁.1 s ht) (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) hD.le)
      (by positivity) (by positivity)
  have hn (s : Site) : 0 ≤ second ν x t y w p s := Dipole.corr_nonneg hν _
  have hu := mul_le_mul h₁.2.1 h₂.2.1 (hn u) (by positivity)
  have hp := mul_le_mul h₁.2.2 h₂.2.2 (hn p) (by positivity)
  have hsum := add_le_add (hw w (by simp)) (add_le_add (hw y (by simp)) (add_le_add hu hp))
  apply le_of_mul_le_mul_right _ (show 0 < a*d/(2*K) by positivity)
  refine (mul_le_mul_of_nonneg_left hl (Dipole.corr_nonneg hν _)).trans
    ((exchange_sum hν x t u v y z w p).trans (hsum.trans_eq ?_))
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
