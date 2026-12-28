module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dilation

/-! Inversion exchanges the two charge orbits. A single physical
time step on the conjugate orbit determines both the pullback curve and
the source normalization on the direct orbit. -/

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

namespace Motion

variable {P : Fiber} [CompleteSpace P.E] (S : Motion P) (d : ℝ) (v : P.E)
    {a t : ℝ}

def Forward : Prop :=
  ∀ a > (0:ℝ), S.H (S.orbit d (S.J v) a) = S.orbit d (S.J v) (a+1)

variable {S d v}

theorem Forward.inverted (h : S.Forward d v) (ha : 0 < a) :
    S.J (S.H (S.J (S.orbit d v a))) = (1+a)^(-(2*d)) • S.orbit d v (a/(1+a)) := by
  rw [S.invert _ _ ha,map_smul,h _ (by positivity),map_smul,
    S.invert _ _ (by positivity),S.twice,smul_smul,← Real.mul_rpow ha.le (by positivity),
    show a * (a⁻¹ + 1) = 1+a by field_simp,
    show (a⁻¹ + 1)⁻¹ = a/(1+a) by field_simp]

theorem Forward.curve (h : S.Forward d v) : Curve P (S.orbit d v) S.terminal d := by
  refine ⟨S.continuous d v,fun t ht a ha => ?_⟩
  rw [S.pull ht,S.act _ _ (by positivity) ha,map_smul,map_smul,map_smul,
    h.inverted (by positivity),smul_smul,
    show (2*t)⁻¹*a/(1+(2*t)⁻¹*a) = a/(a+2*t) by field_simp; ring,
    show 1+(2*t)⁻¹*a = (2*t)⁻¹*(a+2*t) by field_simp; ring,
    Real.mul_rpow (by positivity) (by positivity),← mul_assoc,← Real.rpow_add (by positivity),
    show d + -(2*d) = -d by ring,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),
    inv_inv]

theorem Forward.unit (h : S.Forward d v) :
    S.H (S.J v) = (2:ℝ)^(-d) • S.L 2 (S.J v) := by
  apply smul_right_injective _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-d)).ne'
  have hh := h 1 one_pos
  rw [S.one,map_smul,one_add_one_eq_two,orbit,
    Real.mul_rpow (by norm_num) (by norm_num),← smul_smul] at hh
  exact hh

theorem Forward.primary (h : S.Forward d v) (ht : 0 < t) :
    S.terminal t (t^(-d) • v) = S.orbit d v t := by
  change S.L (2*t) (S.J (S.H (S.J (t^(-d) • v)))) = _
  rw [map_smul,map_smul,h.unit,map_smul,map_smul,map_smul,
    S.reflect _ (by norm_num),S.twice,map_smul,
    S.product _ (by positivity) _ (by positivity),show 2*t*(2:ℝ)⁻¹ = t by ring,
    orbit,Real.mul_rpow (by norm_num) ht.le,smul_smul,mul_comm]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
