module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Chart.Partner
public import UniqueCFT.Field.Ordered.Definition
import Mathlib.Tactic.Ring

/-! A family of tests which stays in the unit diamond at the real edge
and keeps its time order before and after inversion. Shrinking angular
rapidity does not change that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology
open Tube (low high centre Windows)
open Projection (Inside)
open Projection.Inversion (region)
open UniqueCFT (OrderedTest)

variable {n : ℕ} {s r : ℝ} {f g : Fin n → RealTest}

structure Admissible (f : Fin n → RealTest) : Prop extends Windows f where
  real : ∀ i, ∀ x ∈ tsupport ⇑(f i), ∀ t ∈ Ioc (0:ℝ) 1, hyper t x ∈ region
  other : ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), high (flip x) < low (flip y)

theorem inside (h : Windows f) (i) : Inside domain (f i) := ⟨h.compact i,fun _ hx => h.small i _ hx⟩

def Admissible.partner (h : Admissible f) (Δ : ℝ) : Fin n → RealTest :=
  fun i => reflected Δ (h.compact i)

theorem Admissible.windows (h : Admissible f) (Δ : ℝ) : Windows (h.partner Δ) := by
  have hi (i) := reflected_inside Δ (inside h.toWindows i)
  refine ⟨fun i => (hi i).1,fun i _ hx => (hi i).2 hx,fun i j hij x hx y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := reflected_support Δ (h.compact i) hx
  obtain ⟨v,hv,rfl⟩ := reflected_support Δ (h.compact j) hy
  exact h.other i j hij _ hu _ hv

theorem Admissible.in_region (h : Admissible f) (hr : r ≤ 0)
    (he : ∀ i, Image false (Real.exp r) (f i) (g i)) (i) : Inside region (g i) := by
  refine ⟨(he i).inside.1,(he i).inside.2.trans ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h.real i x hx _ ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr hr⟩

theorem polar_time {x : Point 2} (hx : x ∈ domain) (hr : r < 0) :
    polar (Real.exp r) x 0 ∈ Icc (low x * Real.exp r) (high x * Real.exp r) := by
  have hh := Tube.plus_bound (Tube.middle_subset (Tube.centre_mem hr)) hx
  have he : (Complex.exp (centre r)).im = Real.exp r := by
    simp [centre,Complex.exp_im]
  rw [he,Tube.imaginary,Tube.imaginary,point_centre,point_centre] at hh
  simpa [lifted] using hh

theorem polar_positive {x : Point 2} (hx : x ∈ domain) (hr : r < 0) :
    0 < polar (Real.exp r) x 0 :=
  (mul_pos (Tube.low_pos hx) (Real.exp_pos _)).trans_le (polar_time hx hr).1

theorem polar_before {x y : Point 2} (hx : x ∈ domain) (hy : y ∈ domain)
    (hxy : high x < low y) (hr : r < 0) : polar (Real.exp r) x 0 < polar (Real.exp r) y 0 :=
  (polar_time hx hr).2.trans_lt
    ((mul_lt_mul_of_pos_right hxy (Real.exp_pos _)).trans_le (polar_time hy hr).1)

def ordered (h : Windows f) (hr : r < 0) (he : ∀ i, Image true (Real.exp r) (f i) (g i)) :
    OrderedTest n where
  f := g
  compact i := (he i).inside.1
  positive i _ hx := by
    obtain ⟨x,h₁,rfl⟩ := (he i).inside.2 hx
    exact polar_positive ((inside h i).2 h₁) hr
  ordered i j hij _ hx _ hy := by
    obtain ⟨x,h₁,rfl⟩ := (he i).inside.2 hx
    obtain ⟨y,h₂,rfl⟩ := (he j).inside.2 hy
    exact polar_before ((inside h i).2 h₁) ((inside h j).2 h₂) (h.apart i j hij x h₁ y h₂) hr

/-- Measure a Euclidean word in units of s. -/
def dilate (Δ : ℝ) (hs : 0 < s) (u : OrderedTest n) : OrderedTest n where
  f i := stretch Δ (inv_pos.mpr hs) (u.f i)
  compact i := (stretch_inside Δ (inv_pos.mpr hs) (D := univ) (D' := univ)
    (fun _ _ => trivial) ⟨u.compact i,subset_univ _⟩).1
  positive i x hx := by
    have hi := stretch_inside Δ (inv_pos.mpr hs)
      (D := tsupport ⇑(u.f i)) (D' := {y | s⁻¹ • y ∈ tsupport ⇑(u.f i)})
      (fun _ h => h) ⟨u.compact i,Subset.rfl⟩
    exact pos_of_mul_pos_right (show 0 < s⁻¹ * x 0 from u.positive _ _ (hi.2 hx))
      (inv_pos.mpr hs).le
  ordered i j hij x hx y hy := by
    have hi (i) := stretch_inside Δ (inv_pos.mpr hs)
      (D := tsupport ⇑(u.f i)) (D' := {y | s⁻¹ • y ∈ tsupport ⇑(u.f i)})
      (fun _ h => h) ⟨u.compact i,Subset.rfl⟩
    exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hs)).mp
      (show s⁻¹ * x 0 < s⁻¹ * y 0 from u.ordered _ _ hij _ ((hi i).2 hx) _ ((hi j).2 hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
