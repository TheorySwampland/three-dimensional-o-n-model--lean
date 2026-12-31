module

public import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Quadratic
import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Angle
import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Even
import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Power

/-! Exact transverse spectrum in product form. Reflection is applied to
the periodic kernel before choosing the shortest signed displacements. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion

open Shape (Frequency Box)
open Stiffness.Slab (torusKernel)
open FixedCenter.Large (prismMap)

theorem spectrum {N : ℕ+} (L : ℕ+) (M : ℕ) [NeZero M] (β ρ m t : ℝ)
    {j : Fin N} (hj : j ≠ 0) (k : Frequency) :
    Shape.spectrum N L β ρ m M t j k =
      ∑ x : Box L M, torusKernel 0 j β (Shape.field L ρ m t) (prismMap (M*L.val) L.val) x *
        ∏ i, Real.cos (angle L M k x i) := by
  have hc (σ : Box L M → Spin N) :
      Shape.centered N L β ρ m M t j σ = fun x => (σ x).val j := by
    funext x
    rw [Shape.centered, ite_eq_right hj, sub_zero]
  simp only [Shape.spectrum, hc, Shape.fourier, Shape.ensemble]
  rw [mean_power, transform_kernel (M*L.val) L, Complex.ofReal_re, symbol,
    show (Fintype.card (Box L M) : ℝ) = Shape.volume L M from Shape.card_period L M,
    mul_div_cancel_left₀ _ (Shape.volume_pos L (NeZero.pos M)).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion
