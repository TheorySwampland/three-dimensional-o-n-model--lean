module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Edge

/-!
# Splitting an edge table

On the inactive coordinates the coupling is zero and all bonds are
closed. A coordinatewise swap turns the full table into independent
inner and outer tables at fixed spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

variable {V E W : Type}

def splice (R : E → Prop) [DecidablePred R] (b d : E → W) : E → W :=
  fun e => if R e then b e else d e

def swap (R : E → Prop) [DecidablePred R] : Equiv.Perm ((E → W) × (E → W)) where
  toFun p := (splice R p.1 p.2, splice R p.2 p.1)
  invFun p := (splice R p.1 p.2, splice R p.2 p.1)
  left_inv p := by ext e <;> by_cases h : R e <;> simp [splice, h]
  right_inv p := by ext e <;> by_cases h : R e <;> simp [splice, h]

def inner (R : E → Prop) [DecidablePred R] (J : E → ℝ) : E → ℝ := splice R J 0

def outer (R : E → Prop) [DecidablePred R] (J : E → ℝ) : E → ℝ := splice R 0 J

variable {R : E → Prop} [DecidablePred R] {J : E → ℝ}

theorem inner_nonneg (hJ : 0 ≤ J) : 0 ≤ inner R J := fun e =>
  ite_nonneg (hJ e) le_rfl

theorem outer_nonneg (hJ : 0 ≤ J) : 0 ≤ outer R J := fun e =>
  ite_nonneg le_rfl (hJ e)

theorem inner_le (hJ : 0 ≤ J) : inner R J ≤ J :=
  fun e => by
    dsimp only [inner, splice]
    split
    · exact le_rfl
    · exact hJ e

variable [Fintype E] (x y : E → V) (J : E → ℝ) (u : V → I) (c : V → Bool)

theorem weight_split (b d : E → Bool) :
    weight x y J u c (splice R b d) * weight x y 0 u c (splice R d b) =
      weight x y (inner R J) u c b * weight x y (outer R J) u c d := by
  simp only [weight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : R e
  · simp only [inner, outer, splice, ite_eq_left h]
  · simp only [inner, outer, splice, ite_eq_right h, mul_comm]

theorem split_sum (F : (E → Bool) → ℝ) :
    (∑ b, weight x y J u c b * F b) =
      ∑ d, weight x y (outer R J) u c d *
        ∑ b, weight x y (inner R J) u c b * F (splice R b d) := by
  have hz : (∑ d, weight x y 0 u c d) = 1 := by
    rw [sum_weight]
    simp [signWeight]
  let f := fun p : (E → Bool) × (E → Bool) => weight x y J u c p.1 * weight x y 0 u c p.2 * F p.1
  have he : (∑ p, f p) = ∑ b, weight x y J u c b * F b := by
    rw [Fintype.sum_prod_type]
    simp only [f, ← Finset.sum_mul, ← Finset.mul_sum, hz, mul_one]
  rw [← he, ← Equiv.sum_comp (swap R) f, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [swap, Equiv.coe_fn_mk, f, weight_split, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    by ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
