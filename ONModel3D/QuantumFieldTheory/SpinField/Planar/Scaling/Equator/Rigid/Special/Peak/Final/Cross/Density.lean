module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Switch
import Mathlib.Tactic.Ring

/-! Linear decomposition of a first variation. The same
density includes both the covariance and the local subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Cross

variable {F : Frame} {A : Observable} {u : ℝ}

variable {f d : Point 2 → ℝ}

structure Prepared (F : Frame) (u : ℝ) (A : Observable) (f : Point 2 → ℝ) : Prop where
  positive : 0 < F.ρ
  weight : IsBoundedObservable (F.weight f)
  mark : IsBoundedObservable (center F u A f)
  hole : IsBoundedObservable (bulk F u 0 f)

def density (F : Frame) (u : ℝ) (A : Observable) (f : Point 2 → ℝ) (x : Point 2) :=
  cov F f (center F u A f) (F.point x) -
    cut u x * F.mean f (F.point x * bulk F u 0 f)

theorem mean_neg (F : Frame) (f : Point 2 → ℝ) (X : Observable) :
    F.mean f (-X) = -F.mean f X := by
  simpa using mean_smul F f (-1) X

theorem removed_integrable (F : Frame) (hd : Integrable d) (u : ℝ) :
    Integrable (F.removed u 0 d) := by
  change Integrable (fun x => d x * cut u (x-F.position 0))
  simp only [F.position_zero,sub_zero]
  refine hd.mul_bdd (c := 1) (Equator.Quiet.Profile.Insertion.cut_smooth u).continuous.aestronglyMeasurable ?_
  exact .of_forall fun x => (Real.norm_of_nonneg
    (Equator.Quiet.Profile.Insertion.cut_mem u x).1).le.trans
      (Equator.Quiet.Profile.Insertion.cut_mem u x).2

theorem Prepared.first (h : Prepared F u A f) (hd : Integrable d) :
    Integrable (fun x => d x * density F u A f x) ∧
    Cross.first F u A f d = ∫ x, d x * density F u A f x := by
  have hc := Density.covariance h.positive hd h.weight h.mark
  have ha := Density.average h.positive (removed_integrable F hd u) h.weight h.hole
  have he (x : Point 2) : d x * density F u A f x =
      d x * cov F f (center F u A f) (F.point x) -
      F.removed u 0 d x * F.mean f (F.point x * bulk F u 0 f) := by
    rw [density,Frame.removed,Frame.position_zero,sub_zero]
    ring
  simp only [he]
  refine ⟨hc.integrable.sub' ha.integrable,?_⟩
  rw [Cross.first,slope,trim,mean_neg,mul_comm (bulk F u 0 f),ha.value,hc.value,
    integral_sub hc.integrable ha.integrable]
  ring

theorem Prepared.of_curve {f g : ℝ → Point 2 → ℝ} (h : Curve f g)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (ha : IsBoundedObservable A) (u : ℝ) :
    Prepared F u A (f 0) :=
  ⟨hρ,(weight_tangent hρ h).bounded.1,(center_tangent hρ hA ha h u).bounded.1,
    (bulk_tangent hρ hA h u 0).bounded.1⟩

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
