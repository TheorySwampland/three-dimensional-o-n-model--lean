module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Shield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Weak uniform truncation for the actual magnetic response of a
spherical cap. The estimate holds down to zero curvature for finite
radii and survives the full positive source limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction MeasureTheory Filter Real Set
open Collision (Window State)
open NonGaussian (betaChi)
open scoped Topology

theorem positive_cut :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2},
      IsFreeBoundaryState betaChi ν → IsRawField S → p ≠ 0 → Q ∈ clusterLaws ν S p →
      ∀ {Δ s R L : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hR : 0 < R) (hL : 0 < L),
      Δ ∈ Ioo (0:ℝ) (3/2) → 512 ≤ R → R ≤ L → s*R^2 ≤ 1 →
      let M := Rigid.normalizedLaw Q
      measured M Δ hs hL - measured M Δ hs hR ∈ Icc 0 (C / R^3) := by
  obtain ⟨C,hC,h⟩ := shield
  obtain ⟨m,hm,hm'⟩ := flatMass_lower
  let c := (2:ℝ)^(-(3:ℝ))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨C/(c*m),by positivity,?_⟩
  intro ν S p Q hν hS hp hQ Δ s R L hs hR hL hd hr hl ht
  let a := roundTest Δ hs.1 hR
  let b := roundTest Δ hs.1 hL - a
  have ha : Window a := roundTest_window Δ hs.1 hR
  have hb : Window b := diff_window ha (roundTest_window Δ hs.1 hL)
    (roundTest_mono Δ hs.1 hR hL hl)
  have hi (x) (hx : radius x ≤ R) : c ≤ a x := by
    rw [show a x = _ from roundTest_eq Δ hs.1 hR hx]
    exact base_lower hd hs.1 ht hx
  have ho (x) (hx : radius x ≤ R) : b x = 0 := by
    change roundTest Δ hs.1 hL x - roundTest Δ hs.1 hR x = 0
    rw [roundTest_eq Δ hs.1 hL (hx.trans hl),roundTest_eq Δ hs.1 hR hx,sub_self]
  have hf := flat_window Δ hs
  have hz := h hν hS hp hQ ha hb hf hr hc hi ho
    (flat_small Δ (by linarith only [hd.2]) hs) (flat_far Δ hs)
  obtain ⟨hn,he,_⟩ := cluster_response hν hS hp hQ ha hb hf
  have hu := he.trans hz.2
  have hsum : a+b = roundTest Δ hs.1 hL := add_sub_cancel ..
  rw [hsum] at hn hu
  dsimp only [measured]
  rw [← sub_div]
  refine ⟨div_nonneg hn (flatMass_pos hs).le,?_⟩
  apply (div_le_div₀ (by positivity) hu hm (hm' s hs)).trans_eq
  field_simp

theorem response_cut :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
      {Δ : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
      (hQ : Q ∈ clusterLaws ν S p) (h : Scales Q Δ),
      ∀ {s R : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hR : 0 < R), 512 ≤ R → s*R^2 ≤ 1 →
      response (calibrate hν hS hp hQ h).2.1 hs -
        measured (Rigid.normalizedLaw Q) Δ ⟨hs.1.le,hs.2⟩ hR ∈ Icc 0 (C/R^3) := by
  obtain ⟨C,hC,h⟩ := positive_cut
  refine ⟨C,hC,?_⟩
  intro ν S p Q Δ hν hS hp hQ hd s R hs hR hr ht
  have he := calibrate hν hS hp hQ hd
  have hQ' := hQ
  obtain ⟨_,_,hl⟩ := hQ
  have hn (n : ℕ) : 0 < R+n := by positivity
  have hv : Tendsto (fun n : ℕ => R+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hR.le) tendsto_natCast_atTop_atTop
  have hx := measured_limit he.2.1 he.2.2 he.1 hd
    (Recovery.Plane.mirror_preserving hν hS hl) hs hn hv
  refine isClosed_Icc.mem_of_tendsto (hx.sub_const _) (.of_forall fun n => ?_)
  exact h hν hS hp hQ' ⟨hs.1.le,hs.2⟩ hR (hn n) he.1 hr (le_add_of_nonneg_right (by positivity)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
