module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Variance
public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Vector
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Mean
import Mathlib.Tactic

/-! A constant vertical source gives the inverse-area bound for the mean layer displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N L : ℕ+} {β : ℝ}
open Direction (layerMean)

def uniform (L : ℕ+) (i : Fin N) : Source N L :=
  fun q => if q.2 = i then ((L.val : ℝ)^2)⁻¹ else 0

theorem price_uniform (L : ℕ+) (i : Fin N) :
    2 * price (uniform L i) = ((L.val : ℝ)^2)⁻¹ := by
  have hl : (0 : ℝ) < L.val := Nat.cast_pos.mpr L.pos
  simp [price, uniform, Fintype.sum_prod_type, ite_pow, Square, ZMod.card]
  field_simp

theorem reading_uniform (i : Fin N) (s : Layer N L) :
    reading (uniform L i) s = layerMean s i := by
  have h : layerMean s i = (EuclideanSpace.proj i : SpinSpace N →L[ℝ] ℝ) (layerMean s) := rfl
  rw [h, layerMean, map_smul, map_sum]
  simp [reading, uniform, Fintype.sum_prod_type, ite_mul, ← Finset.mul_sum]

theorem mean_variance (L : ℕ+) (hβ : 0 < β) (i : Fin N) :
    (∫ z, (layerMean z.1 i - layerMean z.2 i)^2 ∂pair N L β 1) ≤
      ((L.val : ℝ)^2)⁻¹ / β := by
  simpa only [reading_uniform, price_uniform] using variance hβ (uniform L i)

theorem mean_displacement (N L : ℕ+) (hβ : 0 < β) :
    (∫ z, ‖layerMean z.1 - layerMean z.2‖^2 ∂pair N L β 1) ≤
      (N.val : ℝ) / β / (L.val : ℝ)^2 := by
  rw [displacement β Nat.one_pos Direction.continuous_mean]
  refine (Finset.sum_le_sum (fun i _ => mean_variance L hβ i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
