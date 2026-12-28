module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Higher
import Mathlib.Tactic.Ring

/-! A single four-point homogeneity identity on separated axial
dipoles determines the power of the entire two-point kernel. This
removes the two-point input to the higher-word criterion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Thermal.Crossing.Coulomb (four)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η Δ : ℝ}
    (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem line_of_four
    (h : ∀ t : ℝ, 1 < t → ∀ r : ℝ, 0 < r →
      four (Magnetic.kernel Q) (r • Pair.points 1 t) =
        r ^ (-4 * Δ) * four (Magnetic.kernel Q) (Pair.points 1 t))
    (r : ℝ) (hr : 0 < r) : line Q r = line Q 1 * r ^ (-2 * Δ) := by
  have hs : Tendsto (fun t : ℝ => r*t) atTop atTop := tendsto_id.const_mul_atTop hr
  have ht := (Pair.factor hν hS hp hQ hr).comp hs
  have hu := (Pair.factor hν hS hp hQ one_pos).const_mul (r ^ (-4 * Δ))
  have he : line Q r ^ 2 = r ^ (-4 * Δ) * line Q 1 ^ 2 := by
    refine tendsto_nhds_unique_of_eventuallyEq ht hu ?_
    filter_upwards [eventually_gt_atTop 1] with t h₁
    simpa only [Pair.scale] using! h t h₁ r hr
  have hpos (u : ℝ) (hu : 0 < u) := (line_order hν hS hp hQ hu le_rfl).1
  apply (sq_eq_sq₀ (hpos r hr)
    (mul_nonneg (hpos 1 one_pos) (Real.rpow_nonneg hr.le _))).mp
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le, he, mul_comm (line Q 1 ^ 2),
    show -2 * Δ * ↑(2 : ℕ) = -4 * Δ by push_cast; ring]

theorem pair_of_even (hh : Higher Q Δ) (i j : Fin 2) {x y : Point 2} (hxy : x ≠ y) :
    Magnetic.kernel Q 2 ![i, j] ![x, y] =
      if i = j then line Q 1 * powerKernel Δ x y else 0 := by
  have hpow : ∀ r : ℝ, 0 < r → line Q r = line Q 1 * r ^ (-2 * Δ) := by
    apply line_of_four hν hS hp hQ
    intro t ht r hr
    simpa only [Nat.cast_ofNat] using!
      hh 4 le_rfl (by decide) (fun _ => 0) _ (Pair.distinct one_pos ht) ⟨r, hr⟩
  rw [pair_line hν hS hp hQ i j hxy, hpow _ (radius_pos (sub_ne_zero.mpr hxy))]
  rfl

include hg in
theorem Growth.scales_of_even (hh : Higher Q Δ) : Scales Q Δ :=
  hg.scales_of_higher hν hS hp hQ (fun i j _ _ => pair_of_even hν hS hp hQ hh i j) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
