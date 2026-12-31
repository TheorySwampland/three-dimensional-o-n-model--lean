module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Prism.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After doubling and turning, a spatial gap of a window becomes
a time gap of the new window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Collision.Mirror (point point_apply reflect reflect_apply)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Recovery.Strong.Magnetic (info info_le)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R A L : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}
    {X : Lp ℝ 2 Q.toMeasure} {F : Point 2 → ℝ} {f : RealTest}

theorem window (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hf : Collision.Window f) (h : ∀ x, f x ≠ 0 → x 2 ≤ -(R/2)) :
    ∃ g : RealTest, Collision.Window g ∧ (∀ x, g x ≠ 0 → R/2 ≤ x 0) ∧
      (∫ x, g x) = 2 * ∫ x, f x ∧ Quarter.turn ht hr (reading hu f) = reading hu g := by
  let u := f + reflect 0 f
  let v := fun x : Point 2 => u (tiltMatrix (π/2) *ᵥ x)
  have hc : HasCompactSupport ⇑u := hf.1.add (hf.1.comp_homeomorph mirror)
  have hk : HasCompactSupport v := hc.comp_homeomorph (tiltPoint (π/2))
  have hs : ContDiff ℝ ∞ v :=
    (u.smooth ⊤).comp (Matrix.mulVecLin (tiltMatrix (π/2))).toContinuousLinearMap.contDiff
  let g := hk.toSchwartzMap hs
  refine ⟨g,⟨hk,fun x => add_nonneg (hf.2 _) (hf.2 (point 0 _))⟩,?_,?_,?_⟩
  · intro x hx
    let y := tiltMatrix (π/2) *ᵥ x
    have hy : y 2 = -x 0 := by
      simp [y,tiltMatrix_two]
    by_contra! hh
    have ha : f y = 0 := by
      by_contra h'
      linarith only [h y h',hy,hh]
    have hb : f (point 0 y) = 0 := by
      by_contra h'
      have hm := h _ h'
      rw [point_apply,ite_eq_right (by decide : (2:Fin 3) ≠ 0)] at hm
      linarith only [hm,hy,hh]
    apply hx
    change f y + f (point 0 y) = 0
    rw [ha,hb,add_zero]
  · have hp : MeasurePreserving (tiltPoint (π/2)) volume volume :=
      NonGaussian.Harmonic.Magnetic.preserving (tiltMatrix_orthogonal _)
    refine (hp.integral_comp (tiltPoint (π/2)).toMeasurableEquiv.measurableEmbedding u).trans ?_
    change (∫ x, f x + reflect 0 f x) = _
    rw [integral_add f.integrable (reflect 0 f).integrable,reflect_mass,two_mul]
  change Lp.compMeasurePreserving _ (ht (-(π/2)))
    (reading hu f + Lp.compMeasurePreserving _ hr (reading hu f)) = _
  rw [reflect_reading,← Condition.Laplace.reading_add]
  apply Stack.reading_tilt
  intro x
  rw [neg_neg]
  rfl

theorem measurable (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hR : 0 < R) (hf : Collision.Window f) (h : ∀ x, f x ≠ 0 → R/2 ≤ x 0) :
    AEStronglyMeasurable[info future] (⇑(reading hu f)) Q.toMeasure := by
  have hs : tsupport ⇑f ⊆ {x : Point 2 | R/2 ≤ x 0} :=
    closure_minimal (fun x hx => h x hx) (isClosed_le continuous_const (continuous_apply _))
  refine ⟨_,Measurable.stronglyMeasurable ?_,reading_ae hu _⟩
  let g := fun _ : Point 2 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  exact measurable_const.mul (Recovery.Strong.Magnetic.evaluate (f := componentTest 0 f)
    (hf.1.smul_right (f' := g))
    ((tsupport_smul_subset_left ⇑f g).trans (hs.trans fun _ hx => (half_pos hR).trans_le hx)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism
