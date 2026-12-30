module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Single
import Mathlib.Tactic.Ring

/-! The full lattice response against a spatial direction. The
ordinary density is independent of the direction, and both point
masses are evaluated at their original lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian Stress.Fixed

def pairDensity (F : Frame) (u v : ℝ) (z : Site) (f ω : Point 2 → ℝ) (x : Point 2) :=
  let X := F.insert u 0 f ω
  let Y := F.insert v z f ω
  drive F f ω x * cum F f X Y (F.point x) -
    innerDensity F u 0 f ω (fun H => cov F f H Y) x -
    innerDensity F v z f ω (fun H => cov F f H X) x

def firstMass (F : Frame) (u v : ℝ) (z : Site) (f ω : Point 2 → ℝ) :=
  -endpoint F u 0 f ω (fun H => cov F f H (F.insert v z f ω))

def secondMass (F : Frame) (u v : ℝ) (z : Site) (f ω : Point 2 → ℝ) :=
  -endpoint F v z f ω (fun H => cov F f H (F.insert u 0 f ω))

variable {F : Frame} {W ω b : Point 2 → ℝ}

theorem pair_distribution
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u v : ℝ) (z : Site) :
    let f := F.source W ω
    Integrable (fun x => b x * pairDensity F u v z f ω x) ∧
    F.response u v z W ω b = (∫ x, b x * pairDensity F u v z f ω x) +
      b 0 * firstMass F u v z f ω + b (F.position z) * secondMass F u v z f ω := by
  intro f
  obtain ⟨hw, hx, _⟩ := source_bounds hν hρ hA hW hK ho hb u 0
  have hy := (source_bounds hν hρ hA hW hK ho hb v z).2.1
  obtain ⟨hi, he⟩ :=
    (Density.cumulant hρ (drive_integrable hν hW hK ho hb) hw hx hy).tested
  obtain ⟨hi₁, he₁⟩ := leg_test hν hρ hA hW hK ho hb (Test.covariance hρ hw hy) u 0
  obtain ⟨hi₂, he₂⟩ := leg_test hν hρ hA hW hK ho hb (Test.covariance hρ hw hx) v z
  constructor
  · simpa only [pairDensity, mul_sub, f] using (hi.sub' hi₁).sub' hi₂
  · rw [response_eq hν hρ hA hW hK ho hb, he, he₁,
      cov_comm _ _ (F.insert u 0 _ _) (leg F v z _ _ _), he₂, Frame.position_zero]
    simp only [pairDensity, mul_sub, f, integral_sub hi hi₁, integral_sub (hi.sub' hi₁) hi₂,
      firstMass, secondMass]
    ring

theorem pair_subtract
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u v : ℝ) (z : Site) {ψ : Point 2 → ℝ} (hψ : Continuous ψ)
    (h₀ : b 0 = 0) (h₁ : ψ 0 = 0) (h₂ : ψ (F.position z) = 1) :
    let f := F.source W ω
    F.response u v z W ω b = b (F.position z) * F.response u v z W ω ψ +
      ∫ x, (b x - b (F.position z) * ψ x) * pairDensity F u v z f ω x := by
  intro f
  obtain ⟨hi, he⟩ := pair_distribution hν hρ hA hW hK ho hb u v z
  obtain ⟨hi', he'⟩ := pair_distribution hν hρ hA hW hK ho hψ u v z
  rw [he, he', h₀, h₁, h₂]
  simp only [sub_mul, mul_assoc (b (F.position z)), f, integral_sub hi
    (hi'.const_mul (b (F.position z))), integral_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
