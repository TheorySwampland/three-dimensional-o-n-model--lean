module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Reflect
import Mathlib.Tactic.Ring

/-! Reflection fixes each real trace. Thus the product for the
turned word is the angular translate of the original product
times its reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Critical Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Recovery.Plane (space project mirror_preserving vacuum future)
open Critical.Rotation (Plane)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {ψ : Plane → ℝ} {c σ Δ s : ℝ} {X Y : Lp ℝ 2 Q.toMeasure} {N : ℕ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

def Fixed (X : Field 2 → ℝ) (Q : FieldLaw 2) : Prop :=
  X =ᵐ[Q.toMeasure] X ∘ zeroMirror

theorem fixed_ray (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (h : RayReading hm c ψ X) : Fixed X Q := by
  obtain ⟨_,ha,hl⟩ := id hQ
  obtain ⟨f,hf,hx⟩ := h
  obtain ⟨Z,_,hz⟩ := hf.limit
  have hr := mirror_preserving hν hS hl
  have he := Recovery.Plane.fixed_complex hν hS ha hl hn Z
  have hu : ⇑Z.val =ᵐ[Q.toMeasure] ⇑Z.val ∘ zeroMirror := by
    have hi := Lp.coeFn_compMeasurePreserving Z.val hr
    change ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror hr Z.val) =ᵐ[Q.toMeasure] _ at hi
    rwa [he] at hi
  filter_upwards [hu,hz,hr.quasiMeasurePreserving.ae_eq_comp hz,hx,
    hr.quasiMeasurePreserving.ae_eq_comp hx] with w h₁ h₂ h₃ h₄ h₅
  rw [h₄,h₅]
  exact congrArg (c * ·) (Complex.ofReal_injective ((h₂.symm.trans h₁).trans h₃))

theorem periodic (s : ℝ) (w : Field 2) : tiltField (s+2*π) w = tiltField s w := by
  apply ContinuousLinearMap.ext
  intro f
  rw [tiltField_apply,tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun x => ?_)
  rw [tiltTest_apply,tiltTest_apply,tiltMatrix,tiltMatrix,cos_neg,sin_neg,cos_add_two_pi,
    sin_add_two_pi,cos_neg,sin_neg]

variable {ι : Type*} {f : ι → Field 2 → ℝ}

private theorem reflection_angle (s t : ℝ) (w : Field 2) :
    zeroMirror (tiltField (2*π-s-t) w) = tiltField t (zeroMirror (tiltField (-s) w)) := by
  rw [tilt_mirror,tilt_mirror,tiltField_add,← periodic (-(2*π-s-t)) (zeroMirror w),
    show -(2*π-s-t) + 2*π = t + -(-s) by ring]

private theorem turn_factor (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hf : ∀ i, Fixed (f i) Q) (s : ℝ) (p : ℝ × ι) : ∀ᵐ w ∂Q.toMeasure,
    f p.2 (tiltField (2*π-s-p.1) w) = f p.2 (tiltField p.1 (zeroMirror (tiltField (-s) w))) := by
  filter_upwards [(ht (2*π-s-p.1)).quasiMeasurePreserving.ae_eq_comp (hf p.2)] with w hw
  exact hw.trans (congrArg (f p.2) (reflection_angle s p.1 w))

theorem turned (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hf : ∀ i, Fixed (f i) Q) (s : ℝ) (l : List (ℝ × ι)) :
    angleProduct f (reflect s l) =ᵐ[Q.toMeasure]
      fun w => angleProduct f l (zeroMirror (tiltField (-s) w)) := by
  induction l with
  | nil => exact .of_forall fun _ => by simp [angleProduct,reflect]
  | cons p l ih =>
    have hu : reflect s (p::l) = reflect s l ++ [(2*π-s-p.1,p.2)] := by
      simp [reflect]
    filter_upwards [turn_factor ht hf s p,ih] with w hw hv
    rw [hu,angleProduct_append]
    exact congrArg₂ (· * ·) hw hv

theorem folded (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hf : ∀ i, Fixed (f i) Q) (s : ℝ) (l : List (ℝ × ι)) :
    angleProduct f (fold s l l) =ᵐ[Q.toMeasure]
      fun w => angleProduct f l (tiltField (-s) w) *
        angleProduct f l (zeroMirror (tiltField (-s) w)) := by
  filter_upwards [turned ht hf s l] with w hw
  rw [fold,angleProduct,List.map_append,List.prod_append]
  exact congrArg₂ (· * ·) (angleProduct_shift _ _ _ _) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
