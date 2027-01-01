module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Derivative
import Mathlib.Tactic.Ring

/-! Moving the auxiliary derivative past the source derivative
at an arbitrary time. Only the two source curves and their
common mixed slope enter the statement. -/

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

variable {f g d e : ℝ → Point 2 → ℝ}

theorem translated (h : Curve f g) (a : ℝ) :
    Curve (fun r => f (r+a)) (fun r => g (r+a)) := by
  obtain ⟨K,hK,hk⟩ := h.compact
  have hc : Continuous (fun p : ℝ × Point 2 => (p.1+a,p.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  refine ⟨h.value.comp hc,h.slope.comp hc,fun t x => ?_,K,hK,fun t => hk (t+a)⟩
  simpa only [Function.comp_def,mul_one] using
    (h.has (t+a) x).comp t ((hasDerivAt_id' t).add_const a)

theorem move (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (ha : IsBoundedObservable A) (h : Curve f g) (k : Curve d e) (u t : ℝ) :
    HasDerivAt (fun r => first F u A (f r) (d r))
      (second F u A (f t) (d t) (g t) + first F u A (f t) (e t)) t := by
  have hh := mixed_derivative hρ hA ha (translated h t) (translated k t) u
  rw [zero_add] at hh
  have hi := ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,sub_add_cancel,mul_one] using hh.comp_of_eq t hi (sub_self t).symm

theorem switch (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (ha : IsBoundedObservable A) (h : Curve f g) (k : Curve d e)
    {a b p q : ℝ → Point 2 → ℝ} (h₁ : Curve a b) (h₂ : Curve p q)
    (u t : ℝ) (hf : a 0 = f t) (hb : b 0 = d t) (hp : p 0 = g t) (hq : q 0 = e t)
    {v : ℝ} (hv : HasDerivAt (fun r => first F u A (a r) (p r)) v 0) :
    HasDerivAt (fun r => first F u A (f r) (d r)) v t := by
  have hw := hv.unique (mixed_derivative hρ hA ha h₁ h₂ u)
  rw [hf,hb,hp,hq,symmetric] at hw
  rw [hw]
  exact move hρ hA ha h k u t

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
