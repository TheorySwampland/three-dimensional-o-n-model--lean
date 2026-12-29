module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Flat
import Mathlib.Tactic.Linarith

/-! Apply the positive-ball estimate to the actual compact spherical
source, with its exact sensor normalization. The remaining cost is the
vacuum norm of the omitted part of the source. -/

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

theorem omitted (m : ℕ) :
    let hu := (calibrate hν hS hp h.cluster hs).2.1
    let M := Rigid.normalizedLaw Q
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s L : ℝ} (ht : s ∈ Icc (0:ℝ) 1) (hR : 0 < R) (hL : 0 < L),
        R ≤ L → s*R^2 ≤ 1 →
        measured M Δ ht hL - measured M Δ ht hR ∈ Icc 0
          (C / R^m * ‖valued hu (roundTest Δ ht.1 hL - roundTest Δ ht.1 hR)‖) := by
  intro hu M
  let c := (2:ℝ)^(-(3:ℝ))
  have hd := (calibrate hν hS hp h.cluster hs).1
  obtain ⟨A,hA,h₁⟩ := screen hν hS hp h hs hc (show 0 < c by unfold c; positivity) m
  obtain ⟨B,hB,h₂⟩ := valued_flat hu hd
  obtain ⟨d,hd',h₃⟩ := flatMass_lower
  refine ⟨A*(B+1)/d,by positivity,?_⟩
  filter_upwards [h₁] with R hr
  intro s L ht hR hL hl hcurv
  let a := roundTest Δ ht.1 hR
  let b := roundTest Δ ht.1 hL - a
  have ha : Window a := roundTest_window Δ ht.1 hR
  have hb : Window b := Probe.diff_window ha (roundTest_window Δ ht.1 hL)
    (roundTest_mono Δ ht.1 hR hL hl)
  have hsum : a+b = roundTest Δ ht.1 hL := add_sub_cancel ..
  have hi (x) (hx : radius x ≤ R) : c ≤ (a+b) x := by
    rw [hsum,roundTest_eq Δ ht.1 hL (hx.trans hl)]
    exact Probe.base_lower hd ht.1 hcurv hx
  have ho (x) (hx : radius x ≤ R) : b x = 0 := by
    change roundTest Δ ht.1 hL x - roundTest Δ ht.1 hR x = 0
    rw [roundTest_eq Δ ht.1 hL (hx.trans hl),roundTest_eq Δ ht.1 hR hx,sub_self]
  have hf := Probe.flat_window Δ ht
  obtain ⟨hn,he,_⟩ := Probe.cluster_response hν hS hp h.cluster ha hb hf
  have hy := he.trans (hr (Probe.sum_window ha hb) hf hb (Probe.flat_far Δ ht) hi ho)
  have hz := hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((h₂ ht).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) (norm_nonneg _))
  rw [hsum] at hn hz
  dsimp only [measured]
  rw [← sub_div]
  refine ⟨div_nonneg hn (flatMass_pos ht).le,?_⟩
  apply (div_le_div₀ (by positivity) hz hd' (h₃ s ht)).trans_eq
  change _ / d = A*(B+1)/d / R^m * ‖valued hu b‖
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
