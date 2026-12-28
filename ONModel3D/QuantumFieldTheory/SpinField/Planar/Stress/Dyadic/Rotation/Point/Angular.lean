module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Reflection

/-!
# From raw angular charts and reflections to plane rotations

The same power of N works for all choices of uniform constants.
The bounds involve only the lattice readings at the scale R.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

open QFTInfra.Foundation
open Real (exp)
open Grid (Law)
open Shear (Gap Good Regular gamma rotate slide)
open Harmonic (row seamCost period BoundedCharts Family coeff)

namespace Angular

variable {V : Signal} {L : ℕ → ℝ → ℝ} {ν : Law}
    {N C R b η H : ℝ} {d : ℕ} {t j : Fin 3}

open NonGaussian (betaChi)

theorem comparison {D E : ℝ} (hN : 2000 ≤ N) (hc : 0 ≤ C)
    (hh : 16 * (C+126) ≤ N) (he : 40 ≤ E)
    (hrem : 10 * exp (D * N^17) * (1 / 2 : ℝ)^Shear.degree N ≤ exp (-(3 * N^8)))
    (ha : Atlas ν V R N C) (hs : Slides V R N D)
    (hl : Exact V L N) (hd : DoubleConvex L N E) :
    Harmonic.Comparison (spectrum V N C) L N E := by
  have hp := mul_le_mul_of_nonneg_right he (sq_nonneg N)
  refine ⟨spectrum_zero V N C, ?_, ?_⟩
  · intro i hi b hb a hu k hk
    have hmode := modes hN hb (hd.nonneg i hi b hb) (hl.upper i hi b hb) hu k hk
    exact hmode.trans (Real.exp_le_exp.mpr (add_le_add le_rfl hp))
  intro i hi b hb B hB hm
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [hd.zero b hb]
    have : 0 ≤ E := by linarith only [he]
    positivity
  have hh' := ha.cost hs hN hc hh hrem h hi hb hB hm
  exact (hl.least i hi b hb _ (by positivity) hh').trans (add_le_add le_rfl hp)

theorem angular_estimate :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ C D E P : ℝ, 0 ≤ C → 40 ≤ E → ∀ᶠ N : ℝ in atTop,
      ∀ (ν : Law) (R : ℝ) (m : ℕ) (V : Signal),
        IsFreeBoundaryState betaChi ν → exp (N^200) ≤ R → (m : ℝ) ≤ 2 * N^α →
        Reflection V N E → Atlas ν V R N C → Slides V R N D →
        Shear.Curves ν R N m P → PlaneBound ν R N m := by
  obtain ⟨α, hα, hα', ht⟩ := Harmonic.growing_orders
  refine ⟨α, hα, hα', fun C D E P hc he => ?_⟩
  have he₀ : 0 ≤ E := by linarith only [he]
  filter_upwards [ht E P he₀, Shear.remainder D, eventually_ge_atTop 2000,
    eventually_ge_atTop (16*(C+126))]
    with N hh hr hN hC ν R m V hν hR hm hf ha hs hv
  have hd := hf.doubleConvex he₀ (by linarith only [hN])
  exact hh ν R m _ _ hν hm hd
    (comparison hN hc hC he hr ha hs (hf.exact he₀) hd)
    (ha.readings hN hc hC hR) hv

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
