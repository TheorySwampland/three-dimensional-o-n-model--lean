module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowMass
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cutoff
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Low-frequency Parseval bounds in the dot-product susceptibility
normalization. The only scaling loss is (n a)^3, which is at most one
in the small-mesh regime. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology Pointwise

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def frequencyPolynomial (S : Finset Site) (c : Site → ℝ) (p : Point 2) : ℂ :=
  ∑ z ∈ S, planeWave p (latticePoint 1 z) * (c z : ℂ)

theorem continuous_frequencyPolynomial (S : Finset Site) (c : Site → ℝ) :
    Continuous (frequencyPolynomial S c) :=
  continuous_finsetSum _ fun z _ => (continuous_planeWave_left (latticePoint 1 z)).mul_const _

theorem planeWave_scale (b : Spacing) (z : Site) (ξ : Point 2) :
    planeWave (b.val • ξ) (latticePoint 1 z) = planeWave ξ (latticePoint b.val z) := by
  unfold planeWave latticePoint
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem frequencyPolynomial_scaled (ν : ProbabilityMeasure (SpinConfiguration N))
    (b : Spacing) (f : RealTest) (S : Finset Site) (ξ : Point 2) :
    amplitude ν (meshRadius b) • finiteTransform b f S ξ =
      b.val^3 • frequencyPolynomial S (sampleCoeff ν b f) (b.val • ξ) := by
  rw [finiteTransform,frequencyPolynomial,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [sampleCoeff,planeWave_scale,Complex.ofReal_mul]
  simp only [Complex.real_smul]
  ring

theorem windowMass_scale (b : Spacing) (R : ℝ) (G : Point 2 → ℂ) :
    windowMass R (fun ξ => G (b.val • ξ)) = (b.val^3)⁻¹ * windowMass (b.val*R) G := by
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun ξ => ‖G ξ‖^2)
    (Metric.closedBall 0 R) b.property
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [smul_closedBall' b.property.ne',smul_zero,Real.norm_of_nonneg b.property.le,
    hd,smul_eq_mul] at h
  exact h

theorem windowMass_smul (t R : ℝ) (G : Point 2 → ℂ) :
    windowMass R (fun ξ => t • G ξ) = t^2 * windowMass R G := by
  simp only [windowMass,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]

/-- Change variables p = a ξ and cancel the susceptibility unit. -/
theorem windowMass_finiteTransform (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (b : Spacing) (R : ℝ)
    (f : RealTest) (S : Finset Site) :
    windowMass R (finiteTransform b f S) =
      ((meshRadius b : ℝ) * b.val)^3 *
        (susceptibility ν (meshRadius b) *
          windowMass (b.val*R) (frequencyPolynomial S (sampleCoeff ν b f))) := by
  let n := meshRadius b
  let G := frequencyPolynomial S (sampleCoeff ν b f)
  have he : amplitude ν n ^ 2 * windowMass R (finiteTransform b f S) =
      b.val^3 * windowMass (b.val*R) G := by
    rw [← windowMass_smul,show (fun ξ => amplitude ν n • finiteTransform b f S ξ) =
      (fun ξ => b.val^3 • G (b.val • ξ)) from funext (frequencyPolynomial_scaled ν b f S),
      windowMass_smul,windowMass_scale,← mul_assoc,sq,mul_inv_cancel_right₀ (pow_ne_zero 3 b.property.ne')]
  have h := amplitude_sq_mul hg (meshRadius_pos b)
  calc
    _ = (amplitude ν n ^ 2 * ((n : ℝ)^3 * susceptibility ν n)) *
        windowMass R (finiteTransform b f S) := by rw [h,one_mul]
    _ = ((n : ℝ)^3 * susceptibility ν n) *
      (amplitude ν n ^ 2 * windowMass R (finiteTransform b f S)) := by ring
    _ = _ := by rw [he]; dsimp only [G,n]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
