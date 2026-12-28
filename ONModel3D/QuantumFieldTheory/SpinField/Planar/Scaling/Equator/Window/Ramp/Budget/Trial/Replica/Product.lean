module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Average

/-! The replica average factors over old tags and over the copies of each
Gaussian tag. Every copy of one tag reads the same signal at the amplitude
of one part in the root of the number of copies, so its factor is a power
of one response. Without copies every power is empty. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {X : ℝ} {D : Finset White.Tag} {n k : ℕ}

/-- One copy reads the signal of its tag at the reduced amplitude. -/
private theorem copy_raw (c : Copies X D n) (u : ↥D × Fin n) (σ : Channel.Field)
    (z : Relay.Bit) :
    Signs.raw (c.tag u) σ z =
      1 + (Real.sqrt (n : ℝ))⁻¹ * linear z (White.signal X u.1.val σ) := by
  have hl (i : Fin 2) : Signs.leg (c.tag u) i σ =
      (Real.sqrt (n : ℝ))⁻¹ * White.signal X u.1.val σ i := by
    rw [Signs.leg, Relay.reading_apply, c.support, c.amplitude, card_singleton, sum_singleton,
      Nat.cast_one, div_one, div_eq_inv_mul, mul_assoc]
    rfl
  rw [Signs.raw_eq, Relay.law, linear, mul_sum]
  refine congrArg (1 + ·) (sum_congr rfl fun i _ => ?_)
  rw [hl]
  exact mul_left_comm _ _ _

theorem copy_factor {X : ℝ} {D : Finset White.Tag} {n : ℕ} (c : Copies X D n)
    {A : Finset Tag} (ha : Disjoint A c.labels) {k : ℕ} (ω : Fin k → Channel.Field) :
    (∫ y, ∏ i, Signs.product (A ∪ c.labels) y (ω i) ∂bits) =
      (∫ y, ∏ i, Signs.product A y (ω i) ∂bits) *
        ∏ j ∈ D, response (fun i => White.signal X j (ω i)) (Real.sqrt (n : ℝ))⁻¹ ^ n := by
  rw [factor, factor, prod_union ha]
  congr 1
  rw [Copies.labels, prod_map, Fintype.prod_prod_type, ← prod_coe_sort D]
  refine prod_congr rfl fun j _ => ?_
  simp only [copy_raw, response, prod_const, card_univ, Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
