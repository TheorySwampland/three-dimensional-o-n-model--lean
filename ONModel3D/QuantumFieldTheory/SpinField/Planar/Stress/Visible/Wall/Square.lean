module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Lattice

/-! # Uniform Hilbert–Schmidt estimate between consecutive walls -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

/-- In coordinates weighted by the two deletion marginals the square of
the Hilbert–Schmidt norm is the integral of the squared kernel against
the two finite layer measures. -/
theorem Budget.kernel_square (h : Budget C) (hC : 1 ≤ C) (o : ↥Ω) (hp : 1 ≤ p)
    (hΩ : box (96*s p n) ⊆ Ω) (hi : i < n) :
    (∫ z, kernel o p i z.1 z.2 ^ 2 * (density o p i z.1 * density o p (i+1) z.2)
      ∂(XY.product ↥Ω).prod (XY.product ↥Ω)) ≤ (C^3)^2 := by
  have hc := zero_le_one.trans hC
  let d := density o p
  have hd (j : ℕ) : Good (d j) := good_density o p j
  have hu := ((hd i).cont.comp continuous_fst).fun_mul ((hd (i+1)).cont.comp continuous_snd)
  have hlow := ((continuous_kernel o p i).pow 2).fun_mul hu
  have he := integral_mono (μ := (XY.product ↥Ω).prod (XY.product ↥Ω))
    (hlow.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hu.const_mul ((C^2)^2)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun z => mul_le_mul_of_nonneg_right
      ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
        (h.kernel_bound hc o hp hΩ hi z.1 z.2) 2))
      (mul_nonneg ((hd _).pos z.1).le ((hd _).pos z.2).le))
  refine he.trans ?_
  simp only [Function.comp_apply]
  rw [integral_const_mul,integral_prod_mul (d i) (d (i+1))]
  have hprod := mul_le_mul (h.integral_density o hp hΩ hi.le)
    (h.integral_density o hp hΩ (i := i+1) hi) (integral_nonneg fun _ => ((hd _).pos _).le) hc
  exact (mul_le_mul_of_nonneg_left hprod (sq_nonneg _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
