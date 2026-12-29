module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

/-! The ordered Euclidean limit of the clipped amplitudes determines
the spatially smeared magnetic kernel at every positive ray depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory Complex Set
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open Critical.Rotation (Plane)
open Projection.Entire.Energy.Insertion
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ} {A ε : ℝ}
    {B : ℕ → Fin k → E →L[ℂ] E} {φ : (Fin k → Plane) → ℝ}
    {Q : FieldLaw 2} {l : Fin k → Fin 2} {F : ComplexConfig 2 k → ℂ}

def OnOrdered (C : ℂ → E →L[ℂ] E) (Ω : E) (B : ℕ → Fin k → E →L[ℂ] E)
    (Q : FieldLaw 2) (l : Fin k → Fin 2) (φ : (Fin k → Plane) → ℝ) : Prop :=
  ∀ y ∈ orderedPositiveTimeRegion 2 k,
    Tendsto (fun n => amplitude C Ω (B n) (wickRotate y)) atTop
      (𝓝 (∫ p, (Magnetic.kernel Q k l (spatialAt y p) : ℂ) * (φ p : ℂ)))

theorem spatialAt_ordered {X : Config 2 k} (hx : X ∈ orderedPositiveTimeRegion 2 k)
    (y : Fin k → Plane) : spatialAt X y ∈ orderedPositiveTimeRegion 2 k := by
  intro i
  simpa only [spatialAt,points_time] using hx i

theorem points_tail (u : Fin k → ℝ) (y : Fin k → Plane) (i : Fin k) (j : Fin 2) :
    points u y i j.succ = y i j := Reading.place_tail _ _ _

theorem slice_spatialAt (X : Config 2 k) (y : Fin k → Plane) (ε r : ℝ) :
    Ordered.slice (spatialAt X y) ε r = spatialAt (Ordered.slice X ε r) y := by
  funext i j
  cases j using Fin.cases with
  | zero => simp only [Ordered.slice,spatialAt,points_time,ite_true]
  | succ j =>
    simp only [Ordered.slice,spatialAt,points_tail,Fin.succ_ne_zero,ite_false]

theorem OnOrdered.depth (ho : OnOrdered C Ω B Q l φ) (h : Clock C Ω) (hc : Controlled C B A)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hf : DifferentiableOn ℂ F (forwardTube 2 k))
    (hs : EqOn (fun y => F (wickRotate y)) (fun y => (Magnetic.kernel Q k l y : ℂ))
      (orderedPositiveTimeRegion 2 k)) (he : 0 < ε) (X : Config 2 k) :
    Tendsto (fun n => amplitude C Ω (B n) (approach X (steps k) ε)) atTop
      (𝓝 (∫ y, F (approach (spatialAt X y) (steps k) ε) * (φ y : ℂ))) := by
  let f (n : ℕ) := amplitude C Ω (B n) ∘ Ordered.path X ε
  obtain ⟨R,hR⟩ := h.path_bound hc he
  have hdiff (n) : DifferentiableOn ℂ (f n) (Ordered.domain X ε) :=
    (h.amplitude_diff (B n)).comp (Ordered.path_diff _ _).differentiableOn
      (fun _ hz => Ordered.path_forward he hz)
  have hreal (r : ℝ) (hr : (r:ℂ) ∈ Ordered.domain X ε) :
      Tendsto (fun n => f n r) atTop (𝓝 (smear F φ X ε r)) := by
    have hx : Ordered.slice X ε r ∈ orderedPositiveTimeRegion 2 k := by
      simpa only [Complex.ofReal_re] using Ordered.ordered he hr
    have ht := ho _ hx
    have heq : smear F φ X ε r = ∫ y,
        (Magnetic.kernel Q k l (spatialAt (Ordered.slice X ε r) y) : ℂ) * (φ y : ℂ) := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      simp only [Ordered.path_real,slice_spatialAt]
      exact congrArg (· * (φ y : ℂ)) (hs (spatialAt_ordered hx y))
    simpa only [f,Function.comp_apply,Ordered.path_real,heq] using ht
  have ht := path_tendsto he hdiff (smear_differentiable hf hφ hφc X he)
    (fun n => hR n X) hreal
  simpa only [f,Function.comp_apply,smear,Ordered.path_end] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
