module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Dini

/-! Polarization of the integrated squares justifies the spectral sum
for two different, or differently rotated, continuous families of columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

theorem polarization {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : Layer N L → H} (hx : Continuous x) (hy : Continuous y) :
    (∫ s, ⟪x s,y s⟫_ℂ ∂law N L) =
      (((∫ s, ‖x s + y s‖^2 ∂law N L : ℝ) : ℂ) - ((∫ s, ‖x s - y s‖^2 ∂law N L : ℝ) : ℂ) +
       (((∫ s, ‖x s - Complex.I • y s‖^2 ∂law N L : ℝ) : ℂ) -
        ((∫ s, ‖x s + Complex.I • y s‖^2 ∂law N L : ℝ) : ℂ)) * Complex.I) / 4 := by
  have hi {f : Layer N L → H} (hf : Continuous f) :
      Integrable (fun s => (‖f s‖ : ℂ)^2) (law N L) :=
    Large.Charge.integrable_of_continuous _ ((Complex.continuous_ofReal.comp hf.norm).pow 2)
  have h₁ := hi (hx.fun_add hy)
  have h₂ := hi (hx.fun_sub hy)
  have hy' : Continuous (fun s => Complex.I • y s) := (continuous_const (y := Complex.I)).fun_smul hy
  have h₃ := hi (hx.fun_sub hy')
  have h₄ := hi (hx.fun_add hy')
  simp only [inner_eq_sum_norm_sq_div_four,show (RCLike.I:ℂ) = Complex.I from rfl]
  rw [integral_div]
  erw [integral_add (h₁.sub h₂) ((h₃.sub h₄).mul_const Complex.I)]
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂, integral_mul_const, integral_sub h₃ h₄]
  simp only [← Complex.ofReal_pow,integral_complex_ofReal]

theorem integrated (β : ℝ) {x y : Layer N L → Space N L} (hx : Continuous x)
    (hy : Continuous y) :
    HasSum (fun z => ∫ s, ⟪part β z (x s), part β z (y s)⟫_ℂ ∂law N L)
      (∫ s, ⟪x s,y s⟫_ℂ ∂law N L) := by
  have hy' : Continuous (fun s => Complex.I • y s) := (continuous_const (y := Complex.I)).fun_smul hy
  rw [polarization hx hy]
  refine ((((sum_square β (hx.fun_add hy)).sub (sum_square β (hx.fun_sub hy))).add
    (((sum_square β (hx.fun_sub hy')).sub (sum_square β (hx.fun_add hy'))).mul_right
      Complex.I)).div_const 4).congr_fun ?_
  intro z
  refine (polarization ((part β z).continuous.comp hx) ((part β z).continuous.comp hy)).trans ?_
  simp only [Function.comp_apply,map_add,map_sub,map_smul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
