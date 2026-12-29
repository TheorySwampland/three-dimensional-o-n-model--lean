module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Smoothing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fundamental
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from a local profile inequality to an absolute fixed-angle bound
on the physical potential. Only one time average is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {α p x : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Y H G : ℝ → ℝ}

def WindowCost (H Y : ℝ → ℝ) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    ∀ t : ℝ, |H t| ≤ C * (1 + ∫ u in -R..R, Y (t+u))

structure Support (α : ℝ) (G Y : ℝ → ℝ) : Prop where
  measurable : Measurable Y
  nonneg : ∀ t, 0 ≤ Y t
  weighted : ∀ t, Weighted α Y t
  bound : ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧
    ∀ t, smooth α Y t ≤ B + D*smooth α G t

theorem Support.finish (hs : Support α G Y) (hw : WindowCost H Y)
    (ha : 0 < α) (hh : ∀ t, Weighted α H t)
    (hd : ∀ t, HasDerivAt (smooth α H) (smooth α G t) t)
    {K : ℝ} (hk : 0 ≤ K) (hl : ∀ t, H t ≤ K + K*|t|) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, |smooth α H t| ≤ A := by
  obtain ⟨C,R,hC,hR,h⟩ := hw
  obtain ⟨B,D,hB,hD,hb⟩ := hs.bound
  obtain ⟨W,hW,h₁⟩ := smooth_growth ha hk hh hl
  let T := C*(2*R)*exp (α*R)
  have ht : 0 < T := by unfold T; positivity
  refine bounded (g := smooth α G) hW (.of_forall hd) h₁
    (P := C+T*B) (Q := T*D) (by positivity) (by positivity) ?_
  filter_upwards with t
  refine (smooth_window ha hR.le hC.le (hh t) (hs.weighted t)
    hs.measurable hs.nonneg h).trans ?_
  change C + T*smooth α Y t ≤ _
  linarith only [mul_le_mul_of_nonneg_left (hb t) ht.le]

theorem of_cost (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x ≤ 1/16)
    (hs : Support α (driver (entropy ν) p x) Y)
    (hw : WindowCost (fun t => profile (entropy ν) p (t,x)) Y) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, |potential (entropy ν) α p (t,x)| ≤ A := by
  let H (t : ℝ) := profile (entropy ν) p (t,x)
  have hm : Measurable H := profile_measurable (Plane.strip hν) hp x
  have hh : Weighted α H 0 := profile_weighted hν ha hp hx
  have hd := smooth_primitive ha hm (driver_measurable hν hp x) hh
    (driver_weighted hν ha hp hx) (driver_increment hν hp hx)
  obtain ⟨C,hC,h⟩ := profile_bounds hν hp
  exact hs.finish hw ha (hh.all ha hm) hd hC (fun t => (le_abs_self _).trans (h t x hx).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
