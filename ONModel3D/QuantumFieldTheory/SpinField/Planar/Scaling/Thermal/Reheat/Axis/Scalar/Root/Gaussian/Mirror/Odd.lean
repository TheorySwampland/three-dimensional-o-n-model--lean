module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The odd gain needed for the change of net follows from the estimate
of one approximation step in the tangential sector. The sixth moment on
one free cube is among the moments that are assumed to be bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement (inBox_bounded)
open Contact (ScalarTest)

theorem oddGain_of_controlled {θ A ε : ℝ} (hA : 0 ≤ A)
    (h : Detect.Displacement.Report.Controlled θ A (2+ε) .full) :
    ∃ R : ℕ, OddGain R 1 θ ε A := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  refine ⟨R,?_⟩
  intro b r s X M hr hRr hs hm hX ho hM
  rw [one_mul] at hs
  let ν := XY.freeState b
  have hν : Detect.Row b ν := .of_band b
  have hc := hR r hRr b ν hν s hs hm
  have hb : IsBoundedObservable X := .of_continuous hX.continuous
  have hi : Displacement.Invariant X := by
    intro O σ τ hστ
    have he : τ = rotateConfig O σ := funext fun x => Subtype.ext (hστ x)
    rw [he]
    exact hX.invariant O σ
  let μ := Detect.freeCube b (2*r)
  have hμ : Gaussian.Update.Input b r μ := by
    refine .inr ⟨box (4*(2*r)),Cut.box_subset (by omega),?_⟩
    change volumeLaw b (box (4*(2*r))) 0 (exterior 0) = XY.freeLaw b _
    rw [XY.freeLaw,ContactGrid.aligned_exterior]
  have h₆ : MemLp X 6 μ.toMeasure :=
    hX.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hh := hc.extend hν (inBox_bounded ν hb hX.support) hi ho h₆
  have he : lpNorm X 6 μ.toMeasure = (eLpNorm X 6 μ.toMeasure).toReal :=
    toReal_eLpNorm.symm
  refine hh.trans ?_
  rw [Displacement.Odd.bound,← he]
  exact mul_le_mul_of_nonneg_left (hM μ hμ) (by positivity)

/-- The odd gain for all rows, once the bounded estimate is known for one
step at radii below a small part of the correlation length. -/
theorem oddGain_of_reduces {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (h : Detect.Displacement.Report.Reduces (2+ε) (.axial 0)) :
    ∃ (R : ℕ) (θ C : ℝ), 0 < θ ∧ 0 < C ∧ OddGain R 1 θ ε C := by
  obtain ⟨A,θ,hA,hθ,hc⟩ := Detect.Displacement.Report.gain Current.bounded_twist
    (by positivity) (by linarith) h
  obtain ⟨R,hR⟩ := oddGain_of_controlled hA.le hc
  exact ⟨R,θ,A,hθ,hA,hR⟩

/-- The odd gain holds for all rows at radii below a small part of the
correlation length, with a power strictly above two. -/
theorem oddGain : ∃ (R : ℕ) (θ ε C : ℝ), 0 < θ ∧ 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧
    OddGain R 1 θ ε C := by
  obtain ⟨ε,hε,hε',hm⟩ := Detect.Displacement.Fold.strict Current.bounded_twist
  obtain ⟨R,θ,C,hθ,hC,h⟩ := oddGain_of_reduces hε hε'
    (Detect.Displacement.Report.reduces_of_spread (by decide)
      (Detect.Approximation.spread (le_refl 17)) hm)
  exact ⟨R,θ,ε,C,hθ,hε,hε',hC,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
