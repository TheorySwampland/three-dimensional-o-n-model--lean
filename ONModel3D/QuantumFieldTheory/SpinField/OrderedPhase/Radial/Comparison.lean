module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.ClipPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.ClipEdge
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading

/-! All seven comparisons for a maximal axis state. The perturbation is on one
nearest-neighbor bond, including in the limiting measure. See continuity/small.md,
lines 62–96 and embedding/association/longitudinal.md, lines 33–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Longitudinal ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A : Finset (Fin N)} {i j : Fin N}

private theorem continuous_clip {T C : SpinConfiguration N → ℝ}
    (hT : Continuous T) (hC : Continuous C) (ε : ℝ) : Continuous (clip T C ε) :=
  (continuous_const.min (hT.div_const ε)).mul hC

theorem Split.clipPair (D : Split A i j) (hν : Face.IsMaximal β i ν) (hβ : 0 < β)
    (x y z a : Site) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ covariance (clip (dot A y y) (dot A x z) ε) (fun σ => axisValue i (σ a)) ν.toMeasure ∧
      ε * covariance (clip (dot A y y) (dot A x z) ε) (fun σ => axisValue i (σ a)) ν.toMeasure ≤
      2 * covariance (dot A x y * dot A y z) (fun σ => axisValue i (σ a)) ν.toMeasure := by
  have hc := continuous_clip (continuous_dot A y y) (continuous_dot A x z) ε
  have hp := (continuous_dot A x y).mul (continuous_dot A y z)
  constructor
  · refine D.covariance_nonneg hν hβ hc a ?_
    intro V _ _ π p hpos c h
    exact h.clipped (π x) (π y) (π z) (π a) hε
  have hX : Continuous (fun σ : SpinConfiguration N => (σ a).val i) :=
    (degree_axisValue i).isPolynomial.continuous.comp (continuous_apply a)
  have hu := (hp.const_smul (2 : ℝ)).sub (hc.const_smul ε)
  have he := D.covariance_nonneg hν hβ hu a (fun π _ _ _ h =>
    h.excess (π x) (π y) (π z) (π a) hε)
  rw [covariance_sub_left
    ((hp.const_smul (2:ℝ)).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hc.const_smul ε).memLp_of_hasCompactSupport (.of_compactSpace _))
    (hX.memLp_of_hasCompactSupport (.of_compactSpace _)),
    covariance_smul_left, covariance_smul_left] at he
  exact sub_nonneg.mp he

theorem Split.comparisons (D : Split A i j) (hν : Face.IsMaximal β i ν) (hβ : 0 < β) :
    Comparisons β ν A (axisValue i) where
  diag x a := D.dot_nonneg hν hβ x x a
  upper x y a := by
    refine D.covariance_nonneg hν hβ (continuous_plus A x y) a ?_
    intro V _ _ π p hp c h
    exact h.upper (π x) (π y) (π a)
  lower x y a := by
    refine D.covariance_nonneg hν hβ (continuous_minus A x y) a ?_
    intro V _ _ π p hp c h
    exact h.lower (π x) (π y) (π a)
  lowClip x y a ε hε := by
    have hc := continuous_clip (continuous_one.sub (continuous_dot A x x)) (continuous_dot A x y) ε
    refine D.covariance_nonneg hν hβ ((continuous_dot A x x).add (hc.const_smul ε)) a ?_
    intro V _ _ π p hp c h
    exact h.lowClip (π x) (π y) (π a) hε.1
  highClip x y a ε hε := by
    have hc := continuous_clip (continuous_one.sub (continuous_dot A x x)) (continuous_dot A x y) ε
    refine D.covariance_nonneg hν hβ ((continuous_plus A x y).sub (hc.const_smul ε)) a ?_
    intro V _ _ π p hp c h
    exact h.highClip (π x) (π y) (π a) hε.1
  tilt := D.tilt hν hβ
  clipPair := D.clipPair hν hβ

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
