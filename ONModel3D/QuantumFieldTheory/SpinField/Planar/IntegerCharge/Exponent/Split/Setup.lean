module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Outer

/-! The exponent estimate uses the two physical box averages and the
actual axial charge. The auxiliary annulus has radius between four
and eight inner radii, so both endpoints use the same intermediate sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling.Collision

abbrev mass (ν : State) (j : ℕ) : ℝ := Fusion.A ν (2^j)
abbrev amp (ν : State) (j : ℕ) : ℝ := Fusion.B ν (2^j)
def rate (ν : State) (j : ℕ) := amp ν j / mass ν j

theorem mass_pos {ν : State} (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    0 < mass ν j := Threshold.boxDensity_pos hν (by positivity : 0 < (2:ℕ)^j)

theorem amp_pos {ν : State} (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    0 < amp ν j := Qualification.amplitude_pos hν _

theorem rate_pos {ν : State} (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    0 < rate ν j := div_pos (amp_pos hν j) (mass_pos hν j)

theorem rate_eq (ν : State) (j : ℕ) : rate ν j = relativeAmplitude ν (2^j) := by
  rw [relativeAmplitude,Growth.secondAmplitude_eq]
  rfl

theorem rate_log {ν : State} (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    Real.logb 2 (rate ν j) = -Log.excess ν j := by
  rw [rate_eq, Log.log_relative hν]

theorem rate_mul {ν : State} (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    rate ν j * mass ν j = amp ν j :=
  div_mul_cancel₀ _ (mass_pos hν _).ne'

def Band (j : ℕ) (x y : Site) : Prop :=
  (2:ℝ)^j ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 64 * (2:ℝ)^j

theorem Band.symm {j : ℕ} {x y : Site} (h : Band j x y) : Band j y x := by
  rwa [Band, norm_sub_rev]

def Shell (i : ℕ) (u z : Site) : Prop :=
  ((2^(i+5):ℕ):ℝ) / 8 ≤ ‖z-u‖ ∧ ‖z-u‖ ≤ ((2^(i+5):ℕ):ℝ) / 4

abbrev U (ν : State) (x y u v : Site) : ℝ := Bridge.fourPoint ν x y u v

theorem nonneg {ν : State} (hν : IsFreeBoundaryState betaChi ν) (x y u v : Site) :
    0 ≤ U ν x y u v := by
  rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  exact Bridge.fourPoint_nonneg Threshold.betaChi_pos.le ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
end
