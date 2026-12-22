module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Real
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Cutoff

/-! A single external magnetic leg loses at most a constant times the square root of the inner four-point shortage. This includes a zero exterior row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

def shortage (w q : I → ℝ) := variance g w q ^ 2 - family g w 2 q

theorem deficit_eq (w q : I → ℝ) :
    (3*moments g w q 2^2 - moments g w q 4)/6 = shortage g w q / 8 := by
  rw [second,fourth,shortage]
  ring

theorem shortage_nonneg (hw : 0 ≤ w) (q : I → ℝ) : 0 ≤ shortage g w q := by
  have h := (split g hw q).cumulant_four_nonpos
  rw [(split g hw q).cumulant_four] at h
  linarith only [h,deficit_eq g w q]

theorem weak (hw : 0 ≤ w) (q : I → ℝ) (a : I) :
    spread g w q a * variance g w q - carry g w 1 a q/2 ≤
      2 * Real.sqrt (shortage g w q) * spread g w q a := by
  have h₀ : 0 ≤ (Pi.single a 1 : I → ℝ) := by
    intro i
    simp [Pi.single_apply]
    split <;> simp
  have : Nonempty I := ⟨a⟩
  have h := LeeYang.Pole.one_leg (LY.admits g q) (profile_nonneg hw q) (profile_nonneg h₀ q)
  have he : moments g w q 2 / 2 * inserted g w q a 1 - inserted g w q a 3/6 ≤
      Real.sqrt ((3*moments g w q 2^2 - moments g w q 4)/6) * inserted g w q a 1 := by
    simpa only [moments,inserted,pow_one] using h
  rw [deficit_eq,second,first,third] at he
  have hn := shortage_nonneg g hw q
  have ht : Real.sqrt (shortage g w q / 8) ≤ Real.sqrt (shortage g w q) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,Real.sq_sqrt hn]
    linarith only [hn]
  linarith only [he,mul_le_mul_of_nonneg_right ht (spread_nonneg g hw q a)]

theorem weak_flat (hq : 0 ≤ q) (a : I) (D : Finset I) :
    outer g q a D (fun r => mag g q D - mag g r D) ≤
      2 * Real.sqrt (shortage g (flat D) q) * row g q a D := by
  rw [erase_eq g hq]
  simpa only [spread_flat,variance_flat] using weak g (flat_nonneg D) q a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end
