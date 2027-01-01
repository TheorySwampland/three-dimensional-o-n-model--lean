module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Window
import Mathlib.Tactic.Linarith

/-! A negative spatial margin makes the doubled quarter turn a compact positive test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (reflect point point_apply reflect_apply)
open Cap.Scalar (Test)
open UniqueCFT.Modular (Cyclic standard)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A ε : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ} {F : Point 2 → ℝ}
    {X : Lp ℝ 2 Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open Thermal.Dose.Transport.Physical.Sample.Pole (reflect_compact)

theorem reflected (d : Scalar.Law Q c Δ)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (f : RealTest) :
    Lp.compMeasurePreserving _ hr (Level.reading d.unit f) = Level.reading d.unit (reflect 0 f) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hr).trans
    ((hr.quasiMeasurePreserving.ae_eq_comp (reading_ae d.unit f)).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (reading_ae d.unit _).symm
  funext w
  change c * zeroMirror w (componentTest 0 f) = c * w (componentTest 0 (reflect 0 f))
  exact congrArg (c * ·) (zeroMirror_component w 0 f)

theorem double (d : Scalar.Law Q c Δ) (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    {f : RealTest} (hf : Collision.Window f) (hε : 0 < ε)
    (hs : ∀ x, f x ≠ 0 → x 2 ≤ -ε) :
    ∃ a : Test Q c, Quarter.turn d.tilts hr (Level.reading d.unit f) = Level.reading d.unit a.f := by
  let g := f + reflect 0 f
  have hg : HasCompactSupport ⇑g := hf.1.add (reflect_compact hf.1)
  have hu : tsupport ⇑g ⊆ {x : Point 2 | x 2 ≤ -ε} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le (continuous_apply _) continuous_const)
    by_cases h : f x = 0
    · have hm : f (point 0 x) ≠ 0 := by
        intro he
        exact hx (show f x + f (point 0 x) = 0 by rw [h,he,add_zero])
      simpa only [point_apply,show (2 : Fin 3) ≠ 0 by decide,ite_false,mem_ofPred_eq]
        using hs _ hm
    exact hs x h
  let θ := -(π/2)
  have hc : HasCompactSupport (fun x => g (tiltMatrix (-θ) *ᵥ x)) :=
    hg.comp_homeomorph (tiltPoint (-θ))
  let r : RealTest := hc.toSchwartzMap
    ((g.smooth ⊤).comp (Matrix.mulVecLin (tiltMatrix (-θ))).toContinuousLinearMap.contDiff)
  have hw : Collision.Window r := ⟨hc,fun x => add_nonneg (hf.2 _) (hf.2 _)⟩
  have ht : ∀ x ∈ tsupport ⇑r, 0 < x 0 := by
    intro x hx
    have hm : tsupport ⇑r ⊆ tiltPoint (-θ) ⁻¹' tsupport ⇑g :=
      closure_minimal (fun _ h => subset_closure h) ((isClosed_tsupport _).preimage (tiltPoint (-θ)).continuous)
    have hi : (tiltMatrix (-θ) *ᵥ x) 2 ≤ -ε := hu (hm hx)
    have ha : 0 < (tiltMatrix θ *ᵥ (tiltMatrix (-θ) *ᵥ x)) 0 := by
      simp only [θ,tiltMatrix_zero,cos_neg,cos_pi_div_two,sin_neg,sin_pi_div_two,zero_mul] at hi ⊢
      linarith only [hi,hε]
    rwa [tiltMatrix_tilt,add_neg_cancel,tiltMatrix_id,Matrix.one_mulVec] at ha
  refine ⟨⟨r,hc,hw.2,ht,d.mem hw⟩,?_⟩
  change Lp.compMeasurePreserving _ (d.tilts θ) (Level.reading d.unit f +
    Lp.compMeasurePreserving _ hr (Level.reading d.unit f)) = Level.reading d.unit r
  rw [reflected d hr,← Condition.Laplace.reading_add]
  exact Stack.reading_tilt d.unit (d.tilts θ) fun _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin
end
