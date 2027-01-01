module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Linear

/-! Smooth dependence of the weighted read as a continuous linear
functional on the entire bounded signal space. -/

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
theorem mul_term {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Point 2 → ℝ} {T : Point 2 → V →L[ℝ] ℝ} (h : ContDiff ℝ ∞ a)
    (ht : ContDiff ℝ ∞ T) : ContDiff ℝ ∞ (fun y => a y • T y) :=
  h.smul ht
end Response

theorem smooth_read (F : Frame) (w : Window) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    {ω₀ : Point 2 → Point 2 → ℝ} (hω₀ : ContDiff ℝ ∞ (Function.uncurry ω₀))
    {J : Point 2 → Site → ℝ} (hJ : ∀ k, ContDiff ℝ ∞ (fun x => J x k)) (i : Fin 3) :
    ∃ R : Point 2 → (Point 2 →ᵇ ℝ) →L[ℝ] ℝ, ContDiff ℝ ∞ R ∧
      ∀ x g, R x g = readWeighted F w (ω₀ x) g (J x) i := by
  choose T hT eT using Response.smooth_response F w hν hρ hA hf hω₀
  let A := fun z x => J x z * Source.Insertion.coefficient F w.a w.L i z
  refine ⟨fun x => ∑ z ∈ box (F.extent w.L), A z x • T z x,
    ContDiff.sum (fun z _ => Response.mul_term (V := Response.Signal) ((hJ z).mul contDiff_const) (hT z)),?_⟩
  intro x g
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,eT,readWeighted,A]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
