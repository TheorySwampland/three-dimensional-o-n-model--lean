module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Approximation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Criterion
import Mathlib.Tactic.Ring

/-! On exactly prepared vectors the four weighted perturbations equal half the complex vacuum response. No homogeneity away from the prepared domain is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

theorem weight_exact (hf : Affine M Ω F) (hx : Blend.Prepared M Ω x) :
    Echo.weight F x = F x := by
  by_cases hz : x = 0
  · simp [hz,Echo.weight,hf.zero]
  have hp := norm_pos_iff.mpr hz
  rw [Echo.weight,Read.Mix.direction,← Complex.ofReal_inv,hf.scale hx _ (inv_pos.mpr hp),
    inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_mul]

theorem response_exact (hf : Affine M Ω F) (hx : Blend.Prepared M Ω x) :
    response (Echo.weight F) Ω x = response F Ω x := by
  rw [response,response,weight_exact hf ((Row.origin M Ω).add hx),
    weight_exact hf ((Row.origin M Ω).sub hx)]

theorem value_exact (hf : Affine M Ω F) (hx : Blend.Prepared M Ω x) :
    2 * Echo.value F Ω x = (response F Ω x : ℂ) + I * (response F Ω (-I • x) : ℂ) := by
  have he : ((1:ℂ)/2) = ((1/2:ℝ):ℂ) := by norm_num
  have hh : I/2 = ((1/2:ℝ):ℂ) * I := by rw [← he]; ring
  rw [Echo.value,response_exact hf (hx.smul _),response_exact hf (hx.smul _),he,hh,mul_smul,
    Row.positive hf hx (by norm_num : (0:ℝ)<1/2),
    Row.positive hf (hx.smul I) (by norm_num : (0:ℝ)<1/2),neg_smul,Row.neg]
  push_cast
  ring

theorem self_value (hf : Affine M Ω F) (hy : Y ∈ M.commutant) (hs : star Y = Y) :
    2 * Echo.value F Ω (Y Ω) = (response F Ω (Y Ω) : ℂ) := by
  rw [value_exact hf ⟨Y,hy,rfl⟩,neg_smul,Row.neg,Local.response_imaginary hf hy hs]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
