module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPinLimit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Gram
import Mathlib.Tactic.Ring

/-! Projecting all spins of a slab onto the zero-time lattice plane
has arbitrarily small mean-square cost after the two limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian Margin QFTInfra.Foundation
open Critical.Rotation (Plane)
open scoped Topology ContDiff

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}
    {q : ℝ} {ψ : Plane → ℝ}

theorem pin_cost (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      (∫ σ, (sample S (probeUnit ν S p) (a j) (slabTest n hψ hc) true σ -
        sample S (probeUnit ν S p) (a j) (slabTest n hψ hc) false σ)^2 ∂ν.toMeasure) < ε := by
  let F n := slabTest n hψ hc
  let K (b c : Bool) (n : ℕ) := ∫ u : Point 2 × Point 2, Magnetic.kernel Q 2 ![0,0]
    ![pinPoint b u.1,pinPoint c u.2] * F n u.1 * F n u.2
  have he (b c : Bool) : Tendsto (K b c) atTop (𝓝 (Transfer.planePair Q ψ ψ 0)) :=
    slab_pin_integral_tendsto hν hS hp hQ hq h₂ hy hd hψ hc hψ hc b c
  have hz := ((he true true).sub ((he true false).const_mul 2)).add (he false false)
  rw [show ∀ x : ℝ, x - 2*x + x = 0 by intro x; ring] at hz
  filter_upwards [hz.eventually_lt_const hε] with n hn
  let z := probeUnit ν S p
  let X j := sample S z (a j) (F n)
  have h (b c : Bool) : Tendsto (fun j => ∫ σ, X j b σ * X j c σ ∂ν.toMeasure)
      atTop (𝓝 (K b c n)) := sample_pair_limit hν hS hp ha hl
    (slabTest_compact n hψ hc) (slabTest_compact n hψ hc) b c
  have hl' := ((h true true).sub ((h true false).const_mul 2)).add (h false false)
  filter_upwards [hl'.eventually_lt_const hn,ha.eventually_le_const zero_lt_one] with j hj hj'
  have hx (b : Bool) : MemLp (X j b) 2 ν.toMeasure := sample_memLp ν hS hj' z (F n) b
  exact lt_of_eq_of_lt (by simpa only [sq] using Recovery.Plane.difference (hx true) (hx false)) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
