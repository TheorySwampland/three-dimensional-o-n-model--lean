module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! A change of the punctured record is enough to act on plane vectors.
Two readings correspond when the same measurable function gives both,
in the original and the transformed coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Filter MeasureTheory Set QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_mono info_le record measurable_record)
open Recovery.Plane (space vacuum project planeSpace past future common halfSpace recordSpace)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped InnerProductSpace


variable {D U : Set (Point 2)} {Q : FieldLaw 2}

/-- An involution of the tests, preserving each half space and the joint law.
The domain can exclude a pole on the plane. -/
structure Change (Q : FieldLaw 2) (D : Set (Point 2)) where
  test : Window D → Window D
  twice : Function.Involutive test
  law : ∀ n (f : Fin n → Window D), Stress.SameLaw Q (fun i => (f i).val) (fun i => (test (f i)).val)
  side : ∀ U, U = future ∨ U = past → U ⊆ D ∧
    ∀ f : Window D, tsupport ⇑f.val ⊆ U → tsupport ⇑(test f).val ⊆ U
  shared : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q

namespace Change

variable (R : Change Q D)

def read (ω : Field 2) (i : Window D) : ℝ := ω (R.test i).val

theorem measurable_read : Measurable R.read :=
  Measurable.of_eval fun i => (continuous_eval_const (R.test i).val).measurable

theorem same : Q.toMeasure.map (record D) = Q.toMeasure.map R.read :=
  Recovery.Smooth.Exterior.Ball.same_record (f := fun i : Window D => i.val)
    (g := fun i => (R.test i).val) R.law

def Pairs (x y : Field 2 → ℂ) : Prop :=
  ∃ g : (Window D → ℝ) → ℂ, Measurable g ∧
    x =ᵐ[Q.toMeasure] g ∘ record D ∧ y =ᵐ[Q.toMeasure] g ∘ R.read

variable {R} {x y z x' y' : Field 2 → ℂ}

theorem Pairs.symm (h : R.Pairs x y) : R.Pairs y x := by
  obtain ⟨g,hg,hx,hy⟩ := h
  refine ⟨fun w => g (w ∘ R.test),hg.comp (Measurable.of_eval fun i => measurable_pi_apply _),hy,?_⟩
  refine hx.trans (.of_forall fun ω => congrArg g (funext fun i => ?_))
  change ω i.val = ω (R.test (R.test i)).val
  rw [R.twice i]

theorem Pairs.congr (h : R.Pairs x y) (hx : x =ᵐ[Q.toMeasure] x') (hy : y =ᵐ[Q.toMeasure] y') :
    R.Pairs x' y' := by
  obtain ⟨g,hg,hu,hv⟩ := h
  exact ⟨g,hg,hx.symm.trans hu,hy.symm.trans hv⟩

theorem Pairs.unique (h : R.Pairs x y) (h' : R.Pairs x z) : y =ᵐ[Q.toMeasure] z := by
  obtain ⟨g,hg,hx,hy⟩ := h
  obtain ⟨f,hf,hx',hz⟩ := h'
  refine hy.trans (EventuallyEq.trans ?_ hz.symm)
  have he : g =ᵐ[Q.toMeasure.map (record D)] f :=
    (ae_map_iff (measurable_record D).aemeasurable (measurableSet_eq_fun hg hf)).mpr
      (hx.symm.trans hx')
  rw [R.same] at he
  exact ae_eq_comp R.measurable_read.aemeasurable he

theorem Pairs.combine (h : R.Pairs x y) (h' : R.Pairs x' y')
    {f : ℂ → ℂ → ℂ} (hf : Measurable (Function.uncurry f)) :
    R.Pairs (fun ω => f (x ω) (x' ω)) (fun ω => f (y ω) (y' ω)) := by
  obtain ⟨g,hg,hx,hy⟩ := h
  obtain ⟨k,hk,hx',hy'⟩ := h'
  refine ⟨fun w => f (g w) (k w),hf.comp (hg.prodMk hk),?_,?_⟩
  · filter_upwards [hx,hx'] with ω h₁ h₂ using congrArg₂ f h₁ h₂
  · filter_upwards [hy,hy'] with ω h₁ h₂ using congrArg₂ f h₁ h₂

theorem Pairs.comp (h : R.Pairs x y) {f : ℂ → ℂ} (hf : Measurable f) :
    R.Pairs (f ∘ x) (f ∘ y) := by
  obtain ⟨g,hg,hx,hy⟩ := h
  exact ⟨f ∘ g,hf.comp hg,hx.fun_comp f,hy.fun_comp f⟩

theorem Pairs.integral (h : R.Pairs x y) :
    (∫ ω, x ω ∂Q.toMeasure) = ∫ ω, y ω ∂Q.toMeasure := by
  obtain ⟨g,hg,hx,hy⟩ := h
  have he := congrArg (fun ρ => ∫ z, g z ∂ρ) R.same
  rw [integral_map (measurable_record D).aemeasurable hg.aestronglyMeasurable,
    integral_map R.measurable_read.aemeasurable hg.aestronglyMeasurable] at he
  exact (integral_congr_ae hx).trans (he.trans (integral_congr_ae hy.symm))

theorem Pairs.inner {u v u' v' : Lp ℂ 2 Q.toMeasure}
    (h : R.Pairs u v) (h' : R.Pairs u' v') : ⟪u,u'⟫_ℂ = ⟪v,v'⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  exact (h.combine h' (f := fun a b => ⟪a,b⟫_ℂ)
    (continuous_fst.inner continuous_snd).measurable).integral

theorem Pairs.ae (h : R.Pairs x y) {p : ℂ → Prop} (hp : MeasurableSet {z | p z})
    (hx : ∀ᵐ ω ∂Q.toMeasure, p (x ω)) : ∀ᵐ ω ∂Q.toMeasure, p (y ω) := by
  obtain ⟨g,hg,hx',hy⟩ := h
  have he : ∀ᵐ w ∂Q.toMeasure.map (record D), p (g w) := by
    refine (ae_map_iff (measurable_record D).aemeasurable (hg hp)).mpr ?_
    filter_upwards [hx,hx'] with ω h₁ h₂ using (congrArg p h₂).mp h₁
  rw [R.same] at he
  filter_upwards [hy,ae_of_ae_map R.measurable_read.aemeasurable he] with ω h₁ h₂
  exact (congrArg p h₁).mpr h₂

end Change
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
