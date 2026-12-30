module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cut
import Mathlib.Tactic.Ring

/-! The two cubic factors and one spatial volume cancel also
for a compact double restriction. In the unit chart the restricted
integrand is the ordinary tested variation on a measurable set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Diagonal (Kernel Representation ProbeBound tested testedPulse probe_smooth pulse duration)

variable {K : Kernel} {m : Point 2 → ℝ} {d t s u ε C n h : ℝ} {P : LengthPair}

def restricted (P : LengthPair) (t s ε n h R u : ℝ) (x y : Point 2) :=
  gate R x (fun w => Cap.window n (atPoint s x) * ideal P t s ε h x u w) y

theorem restricted_value (hd : d ≠ 0) (hs : 0 < s) (hh : 0 < h)
    (r : Representation (unitField P d) d (s ^ (-(d / 2))) ε C K m) (B : ProbeBound n h)
    {x z : Point 2} (hc : Carries P (mapped t s x u) (multiplier t s x u))
    (hz : 0 < denominator (atPoint s x) z u) (R : ℝ) :
    restricted P t s ε n h R u x (mapped t s x u z) =
      denominator (atPoint s x) z u ^ 3 * ((chartScale t s x ^ 6)⁻¹ *
        (region t s R).indicator (testedPulse K m ε n h) ((u, atPoint s x), z)) := by
  by_cases hxy : ((u, atPoint s x), z) ∈ region t s R
  · rw [indicator_of_mem hxy]
    obtain ⟨hx, hy⟩ := (region_atPoint hs _ _ _ _ _).mp hxy
    rw [restricted, gate, indicator_of_mem hx, indicator_of_mem hy]
    have he : 2 * (b t s x ⬝ᵥ mapped t s x u z) = Motion.velocity 0 (atPoint s x) z u := by
      rw [mapped, ← physical_path t hs, physical_velocity t hs]
    dsimp only [ideal, weighted, testedPulse, pulse, speedTest]
    rw [movingGate_at t ε hs hz, he]
    by_cases hq : Cap.window n (atPoint s x) = 0
    · simp only [hq, zero_mul, mul_zero]
    by_cases h₀ : z = 0
    · subst z
      simp only [Motion.velocity_zero, path_origin, dotProduct_zero, zero_div, neg_zero, mul_zero, zero_mul]
    have hv : Cap.outside ε z * Cap.slope (unitField P d) d (s ^ (-(d / 2))) z
        (Diagonal.probe h (atPoint s x)) = Diagonal.tested K m ε h (atPoint s x) z :=
      r.response _ _ (probe_smooth hh _) (B.fixed _ hq)
    rw [← hv, carried_eq hd hs (probe_smooth hh _) hc h₀ hz]
    ring
  rw [indicator_of_notMem hxy, mul_zero, mul_zero, restricted, gate]
  rw [region_atPoint hs] at hxy
  by_cases hx : x ∈ Metric.closedBall 0 R
  · rw [indicator_of_mem hx, indicator_of_notMem (fun hy => hxy ⟨hx, hy⟩)]
  rw [indicator_of_notMem hx]

theorem restricted_integral (hd : d ≠ 0) (hs : 0 < s) (hu : 0 ≤ u) (hh : 0 < h)
    (r : Representation (unitField P d) d (s ^ (-(d / 2))) ε C K m) (B : ProbeBound n h)
    {x : Point 2} (hc : Carries P (mapped t s x u) (multiplier t s x u)) (R : ℝ) :
    (∫ y, gate R x (fun p => continuum P t s ε n h ((u, x), p)) y) =
      s^3 * ∫ z, (region t s R).indicator (testedPulse K m ε n h) ((u, atPoint s x), z) := by
  have he (y : Point 2) :
      gate R x (fun p => continuum P t s ε n h ((u, x), p)) y =
        (exp (6 * t) * J s x u ^ 6 * probeFactor t s x u) * restricted P t s ε n h R u x y := by
    by_cases hx : x ∈ Metric.closedBall 0 R <;> by_cases hy : y ∈ Metric.closedBall 0 R <;>
      simp [restricted, gate, continuum, outer, hx, hy]
    ring
  simp only [he, integral_const_mul]
  rw [integral_chart (chartScale_pos t hs x) (atPoint s x) u
    (g := fun z => (region t s R).indicator (testedPulse K m ε n h) ((u, atPoint s x), z))
    (fun _ hz => restricted_value hd hs hh r B hc hz R), ← mul_assoc, ← mul_assoc,
    probe_normalization t hs x hu]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
