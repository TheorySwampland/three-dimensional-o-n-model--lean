module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Derivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the derivative with respect to intensity by a
change of the common optical length. Its two terms involve the
same affine segment and two fixed translates of the length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point radius)
open Strong (density logSize)
open Strong.Regular (value)
open Optics (intensity)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d t : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {p y : Point 2}

theorem intensity_eq (ht : 0 < t) (hd : 0 < d) (p : Point 2) :
    intensity d (logarithm d t p) = t • density d 1 p := by
  funext q
  rw [Pi.smul_apply,smul_eq_mul,density,intensity,intensity,logarithm,
    show -d*(logSize 1 p q - log t/d) = log t + -d*logSize 1 p q by field_simp; ring,
    exp_add,exp_log ht]

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ in
theorem intensity_deriv (ht : 0 < t) (hd : 0 < d)
    (hp : Optics.Whole (t • density d 1 p)) (hy : y ≠ 0) :
    deriv (value A φ d p y) t =
      Surface.variation A φ d (logarithm d t p) 1 y * (-(t⁻¹/d)) := by
  let L := logarithm d t p
  let b (s : ℝ) := log t/d - log s/d
  have he : b t = 0 := sub_self _
  have hb : HasDerivAt b (-(t⁻¹/d)) t :=
    ((Real.hasDerivAt_log ht.ne').div_const d).const_sub _
  have hl : ContDiff ℝ 1 L := (Strong.log_smooth 1 p).sub contDiff_const
  have hm : Optics.Whole (intensity d L) := by unfold L; rwa [intensity_eq ht hd]
  have h₁ : HasDerivAt (fun r : ℝ => Optics.result A φ d (L+r • 1) 0 y)
      (Surface.variation A φ d L 1 y) (b t) := by
    rw [he]
    exact Surface.derivative h A hρ hm hl hy (D := 1) contDiff_const (R := 1) (by simp)
  refine ((h₁.comp t hb).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hl' : L + b s • 1 = logarithm d s p := by
    funext z
    simp only [L,b,logarithm,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    ring
  rw [Function.comp_apply,hl',Optics.result,intensity_eq hs hd]
  rfl

theorem variation_eq (d : ℝ) (L : Point 2 → ℝ) (y : Point 2) :
    let f := intensity d L
    Surface.variation A φ d L 1 y =
      (-2*d) * deriv (Expansion.curve A φ f f L y) 0 + Tangent.optical A φ f L 1 y := by
  intro f
  have he : Surface.delta d L 1 0 = (-d) • f := by
    funext q
    rw [Surface.delta,Surface.ratio_zero,Pi.one_apply,mul_one,Pi.smul_apply,smul_eq_mul,mul_comm]
  let R := Expansion.curve A φ f f L y
  have hv : (fun s => Cloud.compactPair A φ (Expansion.affine f ((-d) • f) s) L 0 y) =
      fun s => R ((-2*d)*s) := by
    funext s
    unfold R
    rw [Expansion.curve,Expansion.affine,Expansion.affine,smul_smul,
      show s*(-d) = -2*d*s/2 by ring]
  rw [Surface.variation,he,Tangent.change]
  change deriv (fun s => Cloud.compactPair A φ (Expansion.affine f ((-d) • f) s) L 0 y) 0 + _ = _
  rw [hv,deriv_comp_mul_left,mul_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
