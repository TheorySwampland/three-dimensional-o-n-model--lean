module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Regular.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Interface.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Measured
import Mathlib.Tactic.Linarith

/-! The optical pair has all the one-variable properties needed
to exchange the spherical integrals. The two intensity limits
and the intermediate estimates use the same calibrated family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed Motion
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Primitive (Control)
open Critical NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d U : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ}

theorem pair (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (h₀ : ∀ᶠ i in u, (∫ σ, (F i).A σ ∂(F i).ν.toMeasure) = 0)
    (hU : ∀ x y, x ≠ y → A.H 2 ![none,none] ![x,y] = vacuum U (y-x))
    (hd : d ∈ Icc 2 3) (hd' : Deformation.Drift φ)
    (G : Axis.Purity.Insert.Grid h.setup.free u (Cloud.time F))
    (hQ : G.Q ∈ primaryLaws ν G.F G.p)
    (hc : Strong.Dilates (Optics.result A φ d))
    (hp : DifferentiablePair (Optics.result A φ d))
    (g : Control)
    (hw : ∀ B > (0:ℝ), ∃ S : Frame.Shell ν B g, ∃ J > (0:ℝ), Near.Bound S 1 J U A φ) :
    Strong.WeakPair (constantKernel (unitField (Optics.result A φ d) d))
      (sourceSlope (Optics.result A φ d) d) d U := by
  have hpos : 0 < d := by linarith only [hd.1]
  obtain ⟨S,J,hJ,hb⟩ := hw Strong.ceiling (exp_pos _)
  have hl := local_law h A hρ hd g hw
  obtain ⟨hv,he⟩ := Strong.Weak.result h A hρ h₀ hU hd hd' hc S hJ hb
  have hm : Strong.Measured (Optics.result A φ d) d :=
    fun _ ht => Surface.measurable h A hρ hd.1 ht
  exact ⟨hpos,fun T ht => ⟨hm T ht,Surface.slope h A hρ hd.1 ht hp⟩,
    fun _ ht _ hy => hp.point_derivative d ht hy,hv,he,
    Strong.Regular.regular hl hpos hc (fun _ ht _ hy => hp.point_derivative d ht hy),
    Strong.strong h A hρ hd hd' G hQ hc hm S hJ hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
