module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Pair

/-! The derivative in the bounded signal variable is exactly the
response on the lattice, with all other variables fixed. -/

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

open Equator.Quiet.Profile.Insertion (cut_compact cut_smooth)

theorem smooth_response (F : Frame) (w : Window) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    {ω₀ : Point 2 → Point 2 → ℝ} (hω₀ : ContDiff ℝ ∞ (Function.uncurry ω₀)) (z : Site) :
    ∃ R : Point 2 → Signal →L[ℝ] ℝ, ContDiff ℝ ∞ R ∧
      ∀ x g, R x g = F.response w.u w.v z (cut w.f) (ω₀ x) g := by
  let p (y : Input) := F.pair w.u w.v z (F.source (cut w.f) (argument ω₀ y)) (argument ω₀ y)
  have hp : ContDiff ℝ ∞ p := paired hν hρ hA (cut_smooth _).continuous (cut_compact hf)
    (family hω₀) w.u w.v z
  let E := ContinuousLinearMap.inr ℝ (Point 2) Signal
  let D := fderiv ℝ p
  have hD : ContDiff ℝ ∞ D := (contDiff_infty_iff_fderiv.mp hp).2
  refine ⟨fun x => (D (x,0)).comp E,(hD.comp
    (contDiff_id.prodMk contDiff_const)).clm_comp contDiff_const,fun x g => ?_⟩
  have hd : HasDerivAt (fun r : ℝ => (x,r • g)) (0,g) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) x).prodMk
      ((hasDerivAt_id' (0:ℝ)).smul_const g)
  have ht := ((contDiff_infty_iff_fderiv.mp hp).1 (x,0)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by simp)
  exact ht.deriv.symm

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
