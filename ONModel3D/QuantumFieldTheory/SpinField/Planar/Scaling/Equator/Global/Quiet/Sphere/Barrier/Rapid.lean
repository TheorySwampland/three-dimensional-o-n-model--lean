module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Omitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Envelope
import Mathlib.Tactic.Linarith

/-! Superpolynomial source truncation, uniform down to zero curvature
at finite volume. Passing the outer endpoint to infinity gives the
same estimate for the physical spherical response. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set
open Collision (Window)
open Probe (transverse valued measured)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {u : ℕ → ℕ} {p : RealTest} {Q : FieldLaw 2} {δ ε Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

include hν hS hp h hs hc

theorem rapid (m : ℕ) :
    let M := Rigid.normalizedLaw Q
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s L : ℝ} (ht : s ∈ Icc (0:ℝ) 1) (hR : 0 < R) (hL : 0 < L),
        R ≤ L → s*R^2 ≤ 1 →
        measured M Δ ht hL - measured M Δ ht hR ∈ Icc 0 (C / R^m) := by
  intro M
  have hu := calibrate hν hS hp h.cluster hs
  have hz := Recovery.Plane.mirror_preserving hν hS h.limit.1
  obtain ⟨A,hA,h₁⟩ := omitted hν hS hp h hs hc (m+(m+1)*4)
  obtain ⟨B,hB,h₂⟩ := Probe.positive_cut
  obtain ⟨C,hC,h₃⟩ := Envelope.local_bound hu.2.1 hu.1
  obtain ⟨D,hD,h₄⟩ := Envelope.tail hu.2.1 hu.1 hs hz
  refine ⟨A*C+A*D+B,by positivity,?_⟩
  filter_upwards [h₁,eventually_ge_atTop 512] with R hr hR'
  intro s L ht hR hL hl hc'
  have hR₁ : 1 ≤ R := by linarith only [hR']
  refine ⟨(hr ht hR hL hl hc').1,auxiliary (m := m)
    (fun _ hx => measured M Δ ht hx) ht.1 hR hL hR₁ hl hA hB hC hD ?_ ?_ ?_⟩
  · intro r h₅ hx hy hv
    exact (h₂ hν hS hp h.cluster ht h₅ hL hu.1 (hR'.trans hx) hy hv).2
  · intro r h₅ hx
    exact (hr ht hR h₅ hx hc').2.trans (mul_le_mul_of_nonneg_left
      (h₃ ht hR h₅ (hR₁.trans hx) hx) (by positivity))
  · intro h₅
    exact (hr ht hR hL hl hc').2.trans (mul_le_mul_of_nonneg_left
      (h₄ ⟨h₅,ht.2⟩ hR hL) (by positivity))

theorem response_rapid (m : ℕ) :
    let hu := (calibrate hν hS hp h.cluster hs).2.1
    let M := Rigid.normalizedLaw Q
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s : ℝ} (ht : s ∈ Ioc (0:ℝ) 1) (hR : 0 < R), s*R^2 ≤ 1 →
        Probe.response hu ht - measured M Δ ⟨ht.1.le,ht.2⟩ hR ∈ Icc 0 (C/R^m) := by
  intro hu M
  have he := calibrate hν hS hp h.cluster hs
  obtain ⟨C,hC,hcut⟩ := rapid hν hS hp h hs hc m
  refine ⟨C,hC,?_⟩
  filter_upwards [hcut] with R hr
  intro s ht hR hcurv
  have hn (n : ℕ) : 0 < R+n := by positivity
  have hv : Tendsto (fun n : ℕ => R+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hR.le) tendsto_natCast_atTop_atTop
  have hx := Probe.measured_limit he.2.1 he.2.2 he.1 hs
    (Recovery.Plane.mirror_preserving hν hS h.limit.1) ht hn hv
  refine isClosed_Icc.mem_of_tendsto (hx.sub_const _) (.of_forall fun n => ?_)
  exact hr ⟨ht.1.le,ht.2⟩ hR (hn n) (le_add_of_nonneg_right (by positivity)) hcurv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
