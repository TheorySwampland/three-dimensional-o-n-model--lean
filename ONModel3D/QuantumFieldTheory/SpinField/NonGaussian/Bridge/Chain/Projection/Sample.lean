module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Quadratic

/-! The reflected Taylor polynomial gives the paired draw for the physical graph. The window variance is its mass and half of the unnormalized shortage is its collision weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

open LeeYang (charCoeff)
open LeeYang.Collision (paired double double_one double_two)
def power (w q : I → ℝ) (n : ℕ) := family g w n q

theorem power_zero (w q : I → ℝ) : power g w q 0 = 1 := family_zero ..
theorem power_one (w q : I → ℝ) : power g w q 1 = variance g w q := family_one ..

theorem sample (w q : I → ℝ) :
    paired (charCoeff (moments g w q)) = double (power g w q) := by
  refine LeeYang.Collision.paired_eq (fun k => ?_) (LeeYang.charCoeff_odd _)
  rw [LeeYang.charCoeff_even,coeff_eq]
  rfl

theorem sample_one (w q : I → ℝ) :
    paired (charCoeff (moments g w q)) 1 = variance g w q := by
  rw [sample,double_one (power_zero ..),power_one]

theorem sample_variance (w q : I → ℝ) :
    LeeYang.Collision.variance (paired (charCoeff (moments g w q))) = shortage g w q / 2 := by
  rw [LeeYang.Collision.variance,sample,double_one (power_zero ..),double_two (power_zero ..),
    power_one,shortage,power]
  ring

theorem start_lower (hw : 0 ≤ w) {k : ℕ} (hs : 0 < variance g w q)
    (ht : ((k:ℝ)+2)^2 * shortage g w q ≤ variance g w q ^ 2) :
    3 * variance g w q^(k+2) ≤ 4 * double (power g w q) (k+2) := by
  have hu := LeeYang.Collision.upper (split g hw q).coeff k
  dsimp only at hu
  rw [sample_one,sample_variance] at hu
  rw [← sample]
  have hh := shortage_nonneg g hw q
  refine LeeYang.Collision.first_half (D := paired (charCoeff (moments g w q))) hs ?_ ?_ ?_
  · rw [sample_variance]; positivity
  · rwa [sample_variance]
  rw [sample_variance]
  linarith only [ht]

theorem sample_result (hw : 0 ≤ w) (hQ : q ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (hs : 0 < variance g w 1)
    (h : variance g w 1 ^ n ≤ 2 * double (power g w q) n) :
    (n:ℝ) * Real.sqrt (shortage g w q) ≤ 12 * variance g w 1 := by
  have hl := LeeYang.Collision.lower (split g hw q).coeff n
  have hu := LeeYang.Collision.le_power (split g hw q).coeff n
  dsimp only at hl
  rw [sample_one,sample_variance,sample] at hl
  rw [sample_one,sample] at hu
  have hd := shortage_nonneg g hw q
  have ha := LeeYang.Collision.frequency hs (variance_nonneg g hw q)
    (variance_mono g hw hQ) (by positivity : 0 ≤ shortage g w q / 2) hn h hl hu
  have he : Real.sqrt (shortage g w q) ≤ 2 * Real.sqrt (shortage g w q / 2) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith only [hd]⟩
  linarith only [ha,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end
