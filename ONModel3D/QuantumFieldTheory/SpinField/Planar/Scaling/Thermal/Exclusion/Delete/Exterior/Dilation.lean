module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Curve

/-! A real dilation orbit and its conjugate under inversion. The
terminal contraction is built from a single time step and a change
of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)

structure Motion (P : Fiber) [CompleteSpace P.E] where
  L : ℝ → P.E →L[ℝ] P.E
  J : P.E →L[ℝ] P.E
  H : P.E →L[ℝ] P.E
  identity : ∀ v, L 1 v = v
  product : ∀ a > (0:ℝ), ∀ b > (0:ℝ), ∀ v, L a (L b v) = L (a*b) v
  dual : ∀ a > (0:ℝ), adjoint (L a) = L a⁻¹
  strong : ∀ v, ContinuousAt (fun a => L a v) 1
  reflect : ∀ a > (0:ℝ), ∀ v, J (L a v) = L a⁻¹ (J v)
  twice : ∀ v, J (J v) = v
  mirror : adjoint J = J
  symmetric : adjoint H = H
  injective : Function.Injective H

namespace Motion

variable {P : Fiber} [CompleteSpace P.E] (S : Motion P) (d : ℝ) (v : P.E)
    {a t : ℝ}

def orbit (a : ℝ) := (2*a)^(-d) • S.L a v

def terminal (t : ℝ) : P.E →L[ℝ] P.E :=
  (S.L (2*t)).comp (S.J.comp (S.H.comp S.J))

theorem one : S.orbit d v 1 = (2:ℝ)^(-d) • v := by
  rw [orbit,mul_one,S.identity]

theorem continuous : ContinuousAt (S.orbit d v) 1 := by
  unfold orbit
  exact ((continuousAt_const.mul continuousAt_id).rpow_const
    (Or.inl (by norm_num : (2:ℝ)*1 ≠ 0))).smul (S.strong v)

theorem act (ht : 0 < t) (ha : 0 < a) :
    S.L t (S.orbit d v a) = t^d • S.orbit d v (t*a) := by
  rw [orbit,orbit,map_smul,S.product t ht a ha,smul_smul,
    show 2*(t*a) = t*(2*a) by ring,Real.mul_rpow ht.le (by positivity),
    ← mul_assoc,← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero,one_mul]

theorem invert (ha : 0 < a) :
    S.J (S.orbit d v a) = a^(-(2*d)) • S.orbit d (S.J v) a⁻¹ := by
  have he : a^(-(2*d)) = a^(-d) * a^(-d) := by
    rw [← Real.rpow_add ha,show -d + -d = -(2*d) by ring]
  rw [orbit,orbit,map_smul,S.reflect a ha,smul_smul,
    Real.mul_rpow (by norm_num) ha.le,
    Real.mul_rpow (by norm_num) (inv_nonneg.mpr ha.le),Real.inv_rpow ha.le,he]
  congr 1
  field_simp

theorem terminal_injective (ht : 0 < t) : Function.Injective (S.terminal t) := by
  have hJ : Function.Injective S.J := Function.LeftInverse.injective (g := S.J) S.twice
  have hL : Function.Injective (S.L (2*t)) := by
    refine Function.LeftInverse.injective (g := S.L (2*t)⁻¹) (fun x => ?_)
    rw [S.product _ (by positivity) _ (by positivity),inv_mul_cancel₀ (by positivity),S.identity]
  exact fun _ _ he => hJ (S.injective (hJ (hL he)))

theorem pull (ht : 0 < t) (x : P.E) :
    adjoint (S.terminal t) x = S.J (S.H (S.J (S.L (2*t)⁻¹ x))) := by
  simp only [terminal,ContinuousLinearMap.adjoint_comp,S.mirror,S.symmetric,
    S.dual (2*t) (by positivity),ContinuousLinearMap.comp_apply]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
