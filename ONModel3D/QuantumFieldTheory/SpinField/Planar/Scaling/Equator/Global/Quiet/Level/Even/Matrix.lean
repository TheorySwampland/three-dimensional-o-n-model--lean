module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pair
import Mathlib.Tactic.Linarith

/-! The magnetic pairs for two tests are twice the real inner products. Keep the cross pair distinct from a common strict upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical NonGaussian Filter MeasureTheory Collision
open Stress.Fixed.Construction
open scoped InnerProductSpace

/-- The information about the two tested fields needed for the comparison. -/
structure Bounds (F : Stable.Data Bool) (A D : ℝ) : Prop where
  stable : Stable.Result F
  group : ∀ p n a b : List Bool, a.length = b.length → Group.Word.Bound F p n a b
  unit : 1 ≤ A
  pair : ∀ i j, (F [i] [j]).re < A
  cross : ∀ i j, i ≠ j → (F [i] [j]).re = D

def tests (f g : RealTest) : Bool → RealTest
  | true => f
  | false => g

variable {ν : State} {S : LatticeFamily} {p f g : RealTest}
    {Q : FieldLaw 2} {c Δ B : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun x => c • x) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun x => c • x))

include hr in
theorem complex_pair (f g : RealTest) :
    (moment (Q.map fun x => c • x) [f] [g]).re = 2 * ⟪reading hu f, reading hu g⟫_ℝ := by
  let R := Q.map fun x => c • x
  have h₀ := hu 0 0 f g
  have h₁ := hu 1 1 f g
  simp only [ite_true] at h₀ h₁
  have hi : Integrable (fun w => magnetic w f * starRingEnd ℂ (magnetic w g)) R.toMeasure := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      integrable_word hr.products [f] [g]
  have hparts (w : Field 2) : (magnetic w f * starRingEnd ℂ (magnetic w g)).re =
      w (componentTest 0 f) * w (componentTest 0 g) +
        w (componentTest 1 f) * w (componentTest 1 g) := by
    simp [magnetic, Complex.mul_re, Complex.mul_im]
  change _ = 2 * ⟪Sphere.Probe.valued hu f, Sphere.Probe.valued hu g⟫_ℝ
  rw [moment_singleton,Sphere.Probe.valued_inner]
  refine (integral_re hi).symm.trans ?_
  change (∫ w, (magnetic w f * starRingEnd ℂ (magnetic w g)).re ∂R.toMeasure) = _
  simp only [hparts]
  refine (integral_add h₀.2.1 h₁.2.1).trans ?_
  rw [h₀.2.2,h₁.2.2,two_mul]
  rfl

include hr in
theorem bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hf : Window f) (hg : Window g)
    (hX : ‖reading hu f‖ ≤ B) (hY : ‖reading hu g‖ ≤ B) :
    Bounds (data (Q.map fun w => c • w) (tests f g)) (1 + 2*B^2)
      (2 * ⟪reading hu f, reading hu g⟫_ℝ) := by
  have hw (i) : Window (tests f g i) := by cases i <;> assumption
  have hb (i) : ‖reading hu (tests f g i)‖ ≤ B := by cases i <;> assumption
  have hh (i j) :
      (data (Q.map fun w => c • w) (tests f g) [i] [j]).re =
        2 * ⟪reading hu (tests f g i),reading hu (tests f g j)⟫_ℝ :=
    complex_pair hu hr _ _
  refine ⟨stable hr hw,group hν hS hp hQ hw c,le_add_of_nonneg_right (by positivity),?_,?_⟩
  · intro i j
    rw [hh]
    have h := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hb i) (hb j) (norm_nonneg _) ((norm_nonneg _).trans hX)))
    nlinarith only [h]
  intro i j h
  rw [hh]
  cases i <;> cases j
  · exact (h rfl).elim
  · exact congrArg (2 * ·) (real_inner_comm _ _)
  · rfl
  · exact (h rfl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
