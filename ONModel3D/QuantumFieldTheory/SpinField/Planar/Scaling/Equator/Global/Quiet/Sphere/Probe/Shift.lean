module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Arrival
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Rigid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Translation of both source windows and the transverse readings
under the same normalized magnetic law. This uses Euclidean rigidity
of a cluster and requires no scaling assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Filter Real
open NonGaussian (betaChi)
open Collision (Window State)
open QFTInfra.Foundation (Point)
open Transformation.Similarity (rigid rigid_apply rigid_law)

def shifted (v : Point 2) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compSubConstCLM ℝ v

theorem shifted_apply (v : Point 2) (f : RealTest) (x : Point 2) :
    shifted v f x = f (x-v) := rfl

theorem shifted_window (v : Point 2) {f : RealTest} (hf : Window f) :
    Window (shifted v f) :=
  ⟨hf.1.comp_homeomorph (Homeomorph.subRight v),fun x => hf.2 (x-v)⟩

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem shifted_pair (v : Point 2) (a f g : RealTest) :
    let M := Rigid.normalizedLaw Q
    transverse M (shifted v a) (shifted v f) (shifted v g) = transverse M a f g := by
  let M := Rigid.normalizedLaw Q
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨_,_,hw,_⟩ := Rigid.normalized_reconstruction hν hS hp hQ (hg.unit hν hS hp hQ)
  let T := rigid 1 (by simp) (-v)
  have ht : Continuous (fun ω : Field 2 => ω.comp T) := (T.precomp ℝ).continuous
  have hm : M.map (fun ω => ω.comp T) = M :=
    rigid_law 1 (by simp) (-v) (cluster_regular hν hS hp hQ) hw
  have he {F : Field 2 → ℝ} (hF : Continuous F) :
      (∫ ω : Field 2, F (ω.comp T) ∂M.toMeasure) = ∫ ω, F ω ∂M.toMeasure := by
    have hl := congrArg ProbabilityMeasure.toMeasure hm
    rw [ProbabilityMeasure.toMeasure_map] at hl
    rw [← integral_map ht.measurable.aemeasurable hF.aestronglyMeasurable,hl]
  have hcomp (i : Fin (2:ℕ+)) (q : RealTest) (ω : Field 2) :
      ω.comp T (componentTest i q) = ω (componentTest i (shifted v q)) := by
    change ω (T (componentTest i q)) = _
    apply congrArg ω
    apply SchwartzMap.ext
    intro x
    simp only [T,rigid_apply,Matrix.one_mulVec,componentTest_apply,shifted_apply,sub_eq_add_neg]
  have hx (q : RealTest) :
      Continuous (fun ω : Field 2 => ω (componentTest 1 q)) := continuous_eval_const _
  have hz := he (continuous_field a).rexp
  have hb := he (((hx f).mul (hx g)).mul (continuous_field a).rexp)
  simp only [Pi.mul_apply,field,hcomp] at hz hb
  exact congrArg₂ (· / ·) hb hz

theorem shifted_arrival (v : Point 2) (a b f : RealTest) :
    let M := Rigid.normalizedLaw Q
    transverse M (a+b) f b =
      transverse M (shifted v a + shifted v b) (shifted v f) (shifted v b) := by
  simpa only [map_add] using (shifted_pair hν hS hp hQ v (a+b) f b).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
