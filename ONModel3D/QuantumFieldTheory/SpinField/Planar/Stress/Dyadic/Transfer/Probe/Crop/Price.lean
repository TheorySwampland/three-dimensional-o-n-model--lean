module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Finite

/-!
# A common motion estimate for short tables at the physical scale

The long table enters through its dimension. The Gaussian factor
uses only the smaller depth at which the labels are retained.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling QFTInfra.Foundation Mesh
open Mesh.Root (Nets Trim)

open Posterior (momentCost)

variable {k : ℕ} {h d a B m M L : ℝ}

theorem crop_price (hk : 4 ≤ (k:ℝ)) (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d)
    (ha : 0 < a) (hB : 1 ≤ B) (hm : |m| ≤ momentCost a B 2)
    (hM : 0 ≤ M) (hL : M ≤ L) :
    Probe.motionRowPrice (Grid.Net.Index k ((d+4)/h) ⊕ Fin 2) L a B m ≤
      Probe.motionWeight a B * (Price.count k d * h⁻¹^3)^2 * Real.exp (-(M^2/4)) := by
  have hdim := Price.dimension hk hh hs hd
  have hp := Probe.motionWeight_pos ha hB
  have hl := pow_le_pow_left₀ hM hL 2
  refine (Probe.motionRowPrice_le _ ha hB hm).trans ?_
  refine mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Grid.dimension_pos _).le hdim 2) hp.le)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
