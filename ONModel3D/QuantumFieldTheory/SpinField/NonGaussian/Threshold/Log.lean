module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Visit

/-! The two normalizations of the same one-visit coefficient in
ratio/arm.md. The scale argument is a radius before taking logarithms
and a dyadic index afterwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory StatisticalMechanics

variable {β : ℝ} [IsBoundaryPhase β]

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : Site → ℝ)

def boxDensity (r : ℕ) : ℝ := boxSum ν r / (r : ℝ)^3

def visitRatio (r : ℕ) : ℝ := P (Pi.single 0 (r : ℤ)) / boxDensity ν r

def axialRatio (r : ℕ) : ℝ := P (Pi.single 0 (r : ℤ)) / axial ν r

def visitLog (j : ℕ) : ℝ :=
  Real.logb 2 (P (Pi.single 0 (↑(2^j : ℕ) : ℤ)) / (boxSum ν (2^j) / (2 : ℝ)^(3*j)))

def axialLog (j : ℕ) : ℝ :=
  Real.logb 2 (P (Pi.single 0 (↑(2^j : ℕ) : ℤ)) / axial ν (2^j))

theorem boxDensity_dyadic (j : ℕ) :
    boxDensity ν (2^j) = boxSum ν (2^j) / (2 : ℝ)^(3*j) := by
  rw [boxDensity,Nat.cast_pow,Nat.cast_two,← pow_mul,mul_comm j]

theorem visitLog_eq (j : ℕ) :
    visitLog ν P j = Real.logb 2 (visitRatio ν P (2^j)) := by
  rw [visitRatio,boxDensity_dyadic]
  rfl

theorem axialLog_eq (j : ℕ) :
    axialLog ν P j = Real.logb 2 (axialRatio ν P (2^j)) := rfl

variable {ν P}

theorem twoPoint_pos (hν : IsFreeBoundaryState β ν) (x : Site) :
    0 < twoPoint ν x := by
  rw [free_unique hν free_boundary]
  exact Bridge.Arm.spinTwoPoint_pos beta_pos x

theorem axial_pos (hν : IsFreeBoundaryState β ν) (r : ℕ) :
    0 < axial ν r := twoPoint_pos hν _

theorem boxDensity_pos (hν : IsFreeBoundaryState β ν) {r : ℕ} (hr : 0 < r) :
    0 < boxDensity ν r := div_pos (boxSum_pos hν r) (by positivity)

theorem visitRatio_pos (hν : IsFreeBoundaryState β ν)
    (hp : ∀ x, 0 < P x) {r : ℕ} (hr : 0 < r) :
    0 < visitRatio ν P r := div_pos (hp _) (boxDensity_pos hν hr)

theorem axialRatio_pos (hν : IsFreeBoundaryState β ν)
    (hp : ∀ x, 0 < P x) (r : ℕ) :
    0 < axialRatio ν P r := div_pos (hp _) (axial_pos hν r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
end
