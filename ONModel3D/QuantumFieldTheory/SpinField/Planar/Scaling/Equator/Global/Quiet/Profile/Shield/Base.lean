module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Soft
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! In an arbitrary nonnegative field, the first pair of annuli
has a fixed finite cost. This uses the twist bound with a zero
comparison field and requires no visit to a primary law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics Filter
open Stress.Fixed Stress.Fixed.Construction.WallGate Stress.Fixed.Gap
open Screen Screen.Positive

structure Separation (C : ℝ) (N : ℕ) : Prop where
  pos : 0 < C
  screen : ∀ R ≥ N, ∀ d : ℕ, 1024^2 * R ≤ d → ∀ a : Site → ℝ, 0 ≤ a →
    ∀ᶠ Ω : Finset Site in atTop, Screened Ω a R d C

private theorem zero_field (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    ∃ k : ℝ, 1 < k ∧ ∀ᶠ R : ℕ in atTop, Strong ν k 0 R := by
  obtain ⟨C,hC,h⟩ := Positive.bound Current.bounded_twist
  refine ⟨Real.exp (Real.pi/2 * (Real.exp (2*C) * C)),
    Real.one_lt_exp_iff.mpr (by positivity),?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with R hR hb a ha _ o
  refine Pressure.soft_to_hard (region_disjoint (Pressure.inner_disjoint hR))
    (Pressure.continuous_source o a) fun t ht => ?_
  have he := hb o t ht 0 le_rfl (fun _ _ => rfl)
  exact Shield.soft o hR (w := 0) le_rfl ha ht.le he hC.le
    (by simpa only [add_zero] using he)

theorem separation (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    ∃ C : ℝ, ∃ N : ℕ, Separation C N := by
  obtain ⟨k,hk,h⟩ := zero_field ν
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hp := attenuation_nonneg k 0
  refine ⟨attenuation k 0 + 1,max 8 N,by positivity,fun R hR d hd a ha => ?_⟩
  have hr : 1024 * radius R (0+1) ≤ d := by simpa only [radius,Nat.zero_add,pow_one,pow_two,mul_assoc] using hd
  filter_upwards [eventually_ge_atTop (box (128*(64 * radius R (0+1)))),
    eventually_ge_atTop ({0} : Finset Site)] with Ω hΩ h₀
  have hs : Stack Ω a k R (0+1) := by
    intro L hL hl
    refine (hN L (by omega)).annulus (by omega)
      (Finset.sdiff_subset.trans ((Critical.Cut.box_subset (by omega)).trans hΩ)) ha ?_
    intro x _
    rw [zero_div]
    exact ha x
  exact hs.reach ⟨0,h₀ (Finset.mem_singleton_self _)⟩ (by omega) ha hk hr
    (le_add_of_nonneg_right zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
