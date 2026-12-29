module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Moment.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrability of a moving covariance row at all physical scales.
The same cost constant works for every small collision window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial)
open QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open Equator.Window.Ramp.Budget.Plan
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {J : ℝ}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
include hν hS hf hw

omit hS hf hw in
private theorem critical_square :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 1 ≤ R →
      (∑ z ∈ box R, twoPoint ν z ^ 2) ≤ K * (R:ℝ)^3 * axial ν R ^ 2 := by
  obtain ⟨α,C,hg⟩ := Scale.growth_of_contact hν Current.bounded_twist
    (Current.Twist.contact_bounds hν)
  exact Row.bubble hg

theorem moment_uniform :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ J : ℝ, 0 < J → ∀ j : ℕ, ∀ᶠ i in atTop,
      let s := clock j
      let a := reciprocal (u i) (h.pos i)
      let b := (scale ν S f Q hh a).val * s.val ^ dimension f Q
      ∀ x : Site, (∑ y ∈ box ⌈J*s.val/a.val⌉₊,
        (a.val/s.val)^3 * (1+b*b*twoPoint ν (x-y))^(4/3:ℝ)) ≤ J*(216+432*J^3+16*((K+216*J^3)*C^2)) := by
  obtain ⟨K,hK,hb⟩ := critical_square hν
  obtain ⟨C,hC,hc⟩ := moment_axis hν hS hf hw h hh
  refine ⟨K,C,hK,hC,fun J hJ j => ?_⟩
  have hs := (clock j).property
  have ht := vanishing_reciprocal h.strict h.pos
  filter_upwards [hc (clock j),ht.eventually_le_const hs,
    ht.eventually_le_const (mul_pos hJ hs)] with i hi h₁ h₂
  let a := reciprocal (u i) (h.pos i)
  exact moment_square hν a.property hs hJ hK.le h₁ h₂
    (hb _ (Nat.ceil_pos.mpr (div_pos hs a.property))) hi

theorem moment (hJ : 0 < J) :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, ∀ᶠ i in atTop,
      let s := clock j
      let a := reciprocal (u i) (h.pos i)
      let b := (scale ν S f Q hh a).val * s.val ^ dimension f Q
      ∀ x : Site, (∑ y ∈ box ⌈J*s.val/a.val⌉₊,
        (a.val/s.val)^3 * (1+b*b*twoPoint ν (x-y))^(4/3:ℝ)) ≤ D := by
  obtain ⟨K,C,hK,hC,hb⟩ := moment_uniform hν hS hf hw h hh
  exact ⟨J*(216+432*J^3+16*((K+216*J^3)*C^2)),by positivity,hb J hJ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
