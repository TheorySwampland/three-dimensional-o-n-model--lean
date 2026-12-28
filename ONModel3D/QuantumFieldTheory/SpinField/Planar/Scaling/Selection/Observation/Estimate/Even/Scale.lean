module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import Mathlib.Tactic.Ring

/-! Uniform scalar prediction decay, including bounded initial scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

open MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : Observable} {l r k : ℕ} {x : Site} {C q : ℝ}

open Displacement (Invariant)

private theorem nested (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 0 < D ∧ ∀ {l r : ℕ} {X : Observable}, 2 ≤ l → l ≤ r →
      IsBoundedObservable X → DependsOn X (box l : Set Site) →
      prediction X r ≤ D * prediction X l := by
  obtain ⟨D,hD,h⟩ := WallGate.cost_inner ht
  refine ⟨D,hD,fun {l r X} hl hr hX hx => ?_⟩
  have hs : 0 < l := by omega
  rw [prediction_wall hX.1 l]
  exact (prediction_le_update (hs.trans_le hr) hr hX).trans
    (WallGate.cube_comparison (h l hl) hD hs hr (hX.gibbsAverage _)
      ((wall_dependsOn hs hX.1 hx).mono (Finset.coe_subset.mpr Finset.sdiff_subset)))

private theorem close (hq : 0 ≤ q) (hr : 0 < r) (hs : r ≤ k*l) :
    1 ≤ (k:ℝ)^q * ((l:ℝ)/r)^q := by
  rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_div_assoc]
  exact Real.one_le_rpow ((one_le_div (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast hs)) hq

/-- A gain stated for sufficiently large initial boxes extends to all
positive radii from two onwards. Short scale intervals use just the
comparison of their two free walls. -/
theorem uniform_gain (ht : Current.BoundedTwist) (hq : 0 < q)
    (hC : 0 < C) (hk : 0 < k) (hg : Infinity.Gain ν q C k) :
    ∃ B : ℝ, 0 < B ∧ ∀ {l r : ℕ} {X : Observable}, 2 ≤ l → l ≤ r →
      IsBoundedObservable X → DependsOn X (box l : Set Site) →
      Invariant X → (∫ σ, X σ ∂ν.toMeasure) = 0 →
      prediction X r ≤ B * ((l:ℝ)/r)^q * prediction X l := by
  obtain ⟨D,hD,hd⟩ := nested ht
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hg.and (eventually_ge_atTop 1))
  have hm' := (hm m le_rfl).2
  let B := D * ((k*m:ℕ):ℝ)^q + C * (m:ℝ)^q * D
  have hp : 0 < m := hm'
  refine ⟨B,by unfold B; positivity,?_⟩
  intro l r X hl hr hX hx hi hz
  have hp₀ := prediction_nonneg X l
  have h₀ := hd hl hr hX hx
  by_cases hs : r ≤ k*m*l
  · have h₁ := close hq.le (by omega : 0 < r) hs
    have h₂ : D ≤ B * ((l:ℝ)/r)^q := by
      refine (le_mul_of_one_le_right hD.le h₁).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact h₀.trans (mul_le_mul_of_nonneg_right h₂ hp₀)
  have hm₀ : m ≤ m*l := Nat.le_mul_of_pos_right _ (by omega)
  have hl' : l ≤ m*l := Nat.le_mul_of_pos_left _ hm'
  have hh : k*(m*l) ≤ r := by rw [← mul_assoc]; exact (lt_of_not_ge hs).le
  have he := (hm _ hm₀).1 X hX (dependsOn_box_mono hl' hx) hi hz r hh
  refine he.trans ((mul_le_mul_of_nonneg_left (hd hl hl' hX hx)
    (by positivity : 0 ≤ C * (((m*l:ℕ):ℝ)/r)^q)).trans ?_)
  rw [Nat.cast_mul, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  have hB : C * (m:ℝ)^q * D ≤ B := le_add_of_nonneg_left (by positivity)
  exact (le_of_eq (by ring : C * ((m:ℝ)^q * ((l:ℝ)/r)^q) * (D * prediction X l) =
    C * (m:ℝ)^q * D * ((l:ℝ)/r)^q * prediction X l)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) hp₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even
