module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Read

/-! Divide the iterated column pairing by the vacuum eigenvalue at the
combined time. The coefficient of each level becomes its heat weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

theorem ratio_value (hb : 0 < b) (m : ℕ) (E : ℝ) :
    value b E ^ m / (b : ℂ)^m = (Real.exp (-(m : ℝ)*E) : ℂ) := by
  rw [value,Complex.ofReal_mul,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hb.ne')),
    ← Complex.ofReal_pow, ← Real.exp_natCast_mul, mul_neg, neg_mul]

theorem weighted (hβ : 0 ≤ β) (hb : 0 < b) (j k : ℕ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) :
    HasSum (fun E => (Real.exp (-((j+k+2 : ℕ) : ℝ)*E) : ℂ) *
      LinearMap.trace ℂ _ (block u hu hk b E))
      ((∫ s, ⟪strip N L β j (u s),strip N L β k s⟫_ℂ ∂law N L) /
        (b : ℂ) ^ (j+k+2)) := by
  refine ((sum_read hβ hb j k u).div_const ((b : ℂ) ^ (j+k+2))).congr_fun ?_
  intro E
  rw [read_eq hb j k u hu hk, ← div_mul_eq_mul_div, ratio_value hb]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
