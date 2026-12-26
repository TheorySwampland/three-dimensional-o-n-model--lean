module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Factor
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Rows

/-! Independent angular integration on the two layers, followed by
the real partition identity for the zero-shift density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

theorem integral_layers {I : Type} [Fintype I] {𝕜 : Type} [RCLike 𝕜]
    (f g : (I → Circle) → 𝕜) :
    (∫ θ, f (fun j => θ (true,j)) * g (fun j => θ (false,j)) ∂XY.product (Bool × I)) =
      (∫ x, f x ∂XY.product I) * ∫ y, g y ∂XY.product I := by
  let F (b : Bool) := if b then f else g
  have h := integral_fintype_prod_eq_prod (E := fun _ : Bool => I → Circle)
    (μ := fun _ => XY.product I) F
  rw [← (Convert.curry_preserving Bool I XY.uniform).integral_comp'] at h
  simp only [Fintype.prod_bool, F, Bool.false_eq_true, ↓reduceIte] at h
  exact h

variable [Fintype V] [Fintype E] (G : Graph N V E)

theorem integral_table (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r)
    (p : Bool) (t : E → ℝ) :
    (∫ x, table G Δ r p t x ∂XY.product (Chain.Vertex V E m)) = (total G Δ r p t : ℂ) :=
  Chain.integral_tableWeight G.u G.v (terminal_nonneg G hr p) (rate_nonneg hΔ hr p) t

theorem integral (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) (t : E → ℝ) :
    (∫ θ, (G.pathDensity Δ (G.film r θ) : ℂ) * G.boost t (G.film r θ) ∂XY.product (Frame V E m)) =
      ((radial G Δ r * total G Δ r true t * total G Δ r false 0 : ℝ) : ℂ) := by
  simp_rw [factor G hΔ r _ t, mul_assoc (radial G Δ r : ℂ)]
  rw [integral_const_mul, integral_layers, integral_table G hΔ hr, integral_table G hΔ hr,
    Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]

theorem integral_zero (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) :
    (∫ θ, G.pathDensity Δ (G.film r θ) ∂XY.product (Frame V E m)) =
      radial G Δ r * total G Δ r true 0 * total G Δ r false 0 := by
  have h := integral G hΔ hr 0
  simp only [boost_zero, mul_one, integral_complex_ofReal, Complex.ofReal_inj] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
