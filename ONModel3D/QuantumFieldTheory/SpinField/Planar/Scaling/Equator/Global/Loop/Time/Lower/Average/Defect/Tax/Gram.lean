module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import Mathlib.Algebra.Order.Star.Real

/-! The short empty column contributes at most the square of its partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect.Tax

open Matrix
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem real_gram_square (V : Matrix I J ℝ) :
    ((V*Vᵀ)^2).trace ≤ (V*Vᵀ).trace^2 := by
  have h := Light.Slab.Spectrum.real_trace_power_le
    (posSemidef_self_mul_conjTranspose V) (m := 1) (n := 2) (by decide) (by decide)
  simpa only [conjTranspose_eq_transpose_of_trivial,pow_one] using h

theorem complex_gram_square (V : Matrix I J ℝ) :
    let W := V.map Complex.ofReal
    (W*Wᵀ*W.map (starRingEnd ℂ)*Wᴴ).trace.re ≤ (V*Vᵀ).trace^2 := by
  let W := V.map Complex.ofReal
  change (W*Wᵀ*W.map (starRingEnd ℂ)*Wᴴ).trace.re ≤ _
  have hconj : W.map (starRingEnd ℂ) = W := by
    ext i j
    exact Complex.conj_ofReal (V i j)
  have hstar : Wᴴ = Wᵀ := by
    ext i j
    simp [W]
  have hgram : W*Wᵀ = (V*Vᵀ).map Complex.ofRealHom := by
    change V.map Complex.ofRealHom * Vᵀ.map Complex.ofRealHom = _
    rw [← Matrix.map_mul]
  rw [hconj,hstar,Matrix.mul_assoc (W*Wᵀ) W Wᵀ,← pow_two,hgram,← Matrix.map_pow,
    ← AddMonoidHom.map_trace Complex.ofRealHom]
  simpa using real_gram_square V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect.Tax
