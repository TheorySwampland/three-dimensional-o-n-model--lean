module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree

/-!
# A power of the magnetic order from angular comparison

The admissible exponent is independent of all constants entering the
bounds on the holomorphic continuations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Grid (Law)
open NonGaussian (betaChi)

theorem growing_orders :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ C D : ℝ, 0 ≤ C → ∀ᶠ N : ℝ in atTop,
      ∀ (ν : Law) (R : ℝ) (m : ℕ) (U : ℕ → Family) (L : ℕ → ℝ → ℝ),
        IsFreeBoundaryState betaChi ν → (m : ℝ) ≤ 2 * N^α →
        DoubleConvex L N C → Comparison U L N C → Readings ν R N U →
        Shear.Curves ν R N m D → PlaneBound ν R N m := by
  obtain ⟨α, hα, hα', hd⟩ := degree_bound
  refine ⟨α, hα, hα', fun C D hC => ?_⟩
  filter_upwards [hd (5*C) (by positivity), of_angular D, eventually_ge_atTop 1]
    with N hn he hN ν R m U L hν hm hl hc hr hq
  have hu := (Real.rpow_le_rpow_of_exponent_le hN hα'.le).trans_eq (Real.rpow_one _)
  refine he ν R C m U L hν (hm.trans (mul_le_mul_of_nonneg_left hu zero_le_two)) hC
    hl hc hr hq ?_
  intro G hs hg d hd₀ hd'
  have hd₁ : 2 * (d : ℝ) ≤ m := by exact_mod_cast hd'.le
  exact hn G hs hg d hd₀ (by linarith only [hd₁, hm])

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
