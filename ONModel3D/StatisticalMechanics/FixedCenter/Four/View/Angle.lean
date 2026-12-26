module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Profile

/-! Normalization of the angular integral at a given radial profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open Large.Plane (place place_other)
open Four.Stream
open Four.Normal (parts)
variable (G : Graph N V E) {s : ℝ}


open scoped ENNReal

variable [Fintype V] [Fintype E]

theorem integrate (hs : 0 < s) (p : Profile N V E) (F : (Table V E → Circle) → ℝ≥0∞) :
    (∫⁻ θ, ENNReal.ofReal (joint G s p θ) * F θ ∂XY.product _) =
      ENNReal.ofReal (G.rho s p * XY.partition (Word.graph G) (Word.rates G s p) 1) *
        ∫⁻ θ, F θ ∂angles G s p := by
  let A := Word.rates G s p
  let Z := XY.partition (Word.graph G) A 1
  have hZ : 0 < Z := XY.partition_pos _ _ _
  rw [angles,Word.law,lintegral_tilted,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  change ENNReal.ofReal (G.rho s p * XY.angleWeight (Word.graph G) A 1 θ) * F θ =
    ENNReal.ofReal (G.rho s p * Z) *
      (ENNReal.ofReal (XY.angleWeight (Word.graph G) A 1 θ / Z) * F θ)
  rw [← mul_assoc,← ENNReal.ofReal_mul (mul_pos (rho_pos G hs p) hZ).le,mul_assoc,
    mul_div_cancel₀ _ hZ.ne']

theorem measurable_integral (s : ℝ) {F : Profile N V E → (Table V E → Circle) → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) :
    Measurable fun p => ∫⁻ θ, F p θ ∂angles G s p :=
  hf.lintegral_kernel_prod_right (κ := Word.kernel (Word.graph G) (continuous_rates G s).measurable)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View
end
