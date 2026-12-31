module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The observed error has a single prefactor independent of the receiving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Real (exp log)
variable {b D W H T d c C L F A E : ℝ} {i : ℕ}

def lowPrice (b C L H F A E : ℝ) :=
  2*(2*(2*C*(L+4*E)+(24*F*E + 12*A))+predictionCost L H)+(2*b^20+2*C+2*F)*(1+H)

theorem low_nonneg (hC : 0 ≤ C) (hL : 0 ≤ L) (hH : 0 ≤ H) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hE : 0 ≤ E) : 0 ≤ lowPrice b C L H F A E := by
  unfold lowPrice predictionCost
  positivity

theorem low_cost (hb : 1 < b) (hC : 0 ≤ C) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hr : exp (-(d*radius W i)) ≤ rate b 12 i) :
    2*(2*(2*(C*(L*rate b 12 i)+2*(C*(2*level b i))*(E*rate b 32 i))+
        (24*F*(E*rate b 32 i)+12*A*exp (-(d*radius W i))))+
        predictionCost L H*rate b 12 (i+1))+
      (2*level b (i+1)+C*(2*level b i)+2*F)*((1+H)*rate b 32 i) ≤
      lowPrice b C L H F A E * rate b 12 i := by
  have hv : level b i * rate b 32 i ≤ rate b 12 i :=
    gain_rate hb.le (by decide : 20+12 ≤ 32) i
  have ht := rate_le hb.le (by decide : 12 ≤ 32) i
  have hs := rate_succ hb.le 12 i
  have hp : 0 ≤ predictionCost L H := by unfold predictionCost; positivity
  have hj : level b (i+1) = b^20*level b i := pow_succ' _ _
  rw [hj,lowPrice]
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hC hE),
    mul_le_mul_of_nonneg_left ht (mul_nonneg hF hE),
    mul_le_mul_of_nonneg_left hr hA,mul_le_mul_of_nonneg_left hs hp,
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (b^20+C)*(1+H)),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ F*(1+H))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
