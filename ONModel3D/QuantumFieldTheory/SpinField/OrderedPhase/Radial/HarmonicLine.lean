module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.ExpansionDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.LinearMoment

/-! The Ward functional fixes the proportionality coefficient in the radial
rank bound. This is the vector identity (1) of continuity/small.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Longitudinal PolynomialField

variable {N : ℕ+} {β k c d : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {T : Spin N → ℝ}
    {E : (Spin N → ℝ) →ₗ[ℝ] ℝ}

private theorem rate_eq {a b u v t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (he : 4 * (t * (u * b + v * a)) = k * (2 * (t * a))) :
    k - 2*v = 2 * (b/a) * u := by
  apply mul_right_cancel₀ (show 2 * (t*a) ≠ 0 by positivity)
  field_simp
  apply mul_left_cancel₀ ht.ne'
  linarith only [he]

theorem harmonic_wave (hν : Face.IsMaximal β x ν) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hw : HasWave (encode N) ν W) (hxy : x ≠ y)
    (hE : ∀ F, Continuous F → E F = axisMean ν F)
    (hM : Moments E (axisValue x) (axisValue y) T (N.val : ℝ) k)
    (hT : DegreeLE 2 T) (ht : RotationDerivative (axisGenerator x y) T 0)
    (hcd : c^2 + d^2 = 1) (hc : 0 < c) (hd : 0 < d)
    (ha : Associated ν.toMeasure (tilted (axisValue x) (axisValue y) T c d))
    (hr : ∀ s, tilted (axisValue x) (axisValue y) T c d s ∈ Set.Icc 0 1) :
    let r := tilted (axisValue x) (axisValue y) T c d
    W (polynomial N.val k r) =
      (2 * (a₄ E (axisValue x) (axisValue y) / a₂ E (axisValue x) (axisValue y)) *
        (c^2 - center N.val k)) • W r := by
  intro r
  have hnum : 1 < (N.val : ℝ) := by exact_mod_cast (show 1 < N.val from hN)
  have he := maximal_axis_ergodic hν hβ
  have hdeg := degree_tilted x y hT c d
  obtain ⟨a, hspan⟩ := Submodule.mem_span_singleton.mp (ha.square_span hN hβ he hw hdeg hr)
  have hu := tilted_square_derivative hxy ht c d
  have hv := tilted_derivative hxy ht c d
  have hder := hw.derivative_eq_smul he hβ (hdeg.pow 2) (hdeg.mono (by decide)) hxy
    hu hv hspan.symm
  rw [← hE _ hu.continuous_deriv, ← hE _ hv.continuous_deriv, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, hM.mixed_tilted hnum hcd, hM.mixed_eval] at hder
  have hrate := rate_eq (a₂_pos hν hβ hm hxy hE) (mul_pos hc hd) hder
  have h1 : W 1 = 0 := hw.const 1
  have hs : a • W r = W (r^2) := hspan
  rw [polynomial, map_add, map_smul, h1, smul_zero, add_zero, map_sub, ← hs, map_smul,
    ← sub_smul, hrate]

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
