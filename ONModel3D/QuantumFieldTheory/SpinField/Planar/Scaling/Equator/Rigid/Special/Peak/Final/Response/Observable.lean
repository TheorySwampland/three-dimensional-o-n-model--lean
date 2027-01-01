module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Ambient

/-! Bounded Borel observables depending smoothly on the parameter
in supremum norm. No smoothness in the spin variable is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile (amp codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff BoundedContinuousFunction

namespace Response

open Selection.Network.Table (Label)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame} {X Y : E → Observable}

structure Smooth (X : E → Observable) : Prop where
  measurable : ∀ e, Measurable (X e)
  lift : ∃ f : E → Ambient, ContDiff ℝ ∞ f ∧ ∀ e σ, f e (Label.of σ) = X e σ

namespace Smooth

theorem bound (h : Smooth X) (e : E) : IsBoundedObservable (X e) := by
  obtain ⟨f,_,he⟩ := h.lift
  refine ⟨h.measurable e,‖f e‖,fun σ => ?_⟩
  rw [← he,← Real.norm_eq_abs]
  exact (f e).norm_coe_le_norm _

theorem constant {A : Observable} (h : IsBoundedObservable A) :
    Smooth (fun _ : E => A) := by
  obtain ⟨C,hC⟩ := h.2
  let f : Ambient := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun σ : Label Spin => A σ.val) C (fun σ => (Real.norm_eq_abs _).le.trans (hC σ.val))
  exact ⟨fun _ => h.1,fun _ => f,contDiff_const,fun _ _ => rfl⟩

theorem mul (h : Smooth X) (k : Smooth Y) : Smooth (fun x => X x * Y x) := by
  obtain ⟨f,hf,ef⟩ := h.lift
  obtain ⟨g,hg,eg⟩ := k.lift
  refine ⟨fun x => (h.measurable x).mul (k.measurable x),_,hf.mul hg,fun x σ => ?_⟩
  exact congrArg₂ (· * ·) (ef x σ) (eg x σ)

theorem sub (h : Smooth X) (k : Smooth Y) : Smooth (fun x => X x - Y x) := by
  obtain ⟨f,hf,ef⟩ := h.lift
  obtain ⟨g,hg,eg⟩ := k.lift
  refine ⟨fun x => (h.measurable x).sub (k.measurable x),_,hf.sub hg,fun x σ => ?_⟩
  exact congrArg₂ (· - ·) (ef x σ) (eg x σ)

theorem smul (h : Smooth X) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    Smooth (fun x => g x • X x) := by
  obtain ⟨f,hf,ef⟩ := h.lift
  refine ⟨fun x => measurable_const.mul (h.measurable x),_,hg.smul hf,fun x σ => ?_⟩
  exact congrArg (g x * ·) (ef x σ)

theorem neg (h : Smooth X) : Smooth (fun x => -X x) := by
  obtain ⟨f,hf,ef⟩ := h.lift
  exact ⟨fun x => (h.measurable x).neg,_,hf.neg,fun x σ => congrArg Neg.neg (ef x σ)⟩

theorem exp (h : Smooth X) : Smooth (fun x σ => Real.exp (X x σ)) := by
  obtain ⟨f,hf,ef⟩ := h.lift
  exact ⟨fun x => (h.measurable x).exp,_,smooth_exp.comp hf,fun x σ =>
    (ambient_exp (f x) σ).trans (congrArg Real.exp (ef x σ))⟩

theorem mean (h : Smooth X) (F : Frame) :
    ContDiff ℝ ∞ (fun x => ∫ σ, X x σ ∂F.ν.toMeasure) := by
  obtain ⟨f,hf,ef⟩ := h.lift
  obtain ⟨I,hI⟩ := average F
  suffices h : I ∘ f = fun x => ∫ σ, X x σ ∂F.ν.toMeasure by rw [← h]; exact I.contDiff.comp hf
  funext x
  have he : (fun σ => f x (Label.of σ)) = X x := funext (ef x)
  exact (hI _ (he.symm ▸ h.measurable x)).trans (congrArg (fun Y : Observable =>
    ∫ σ, Y σ ∂F.ν.toMeasure) he)

theorem tilted {f : E → Point 2 → ℝ} (h : Smooth X)
    (hw : Smooth (fun x => F.weight (f x))) :
    ContDiff ℝ ∞ (fun x => F.mean (f x) (X x)) :=
  ((h.mul hw).mean F).div (hw.mean F) (fun x => (Source.Insertion.mass_pos (hw.bound x)).ne')

end Smooth
end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
