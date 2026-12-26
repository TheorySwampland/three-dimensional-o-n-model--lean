module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Density
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Definition
import Mathlib.Tactic

/-! Normalized square root densities for the spatially constant transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

def variance (ρ : ℝ) (r : ℕ) : ℝ := r / (4 * ρ)

def joint (ρ : ℝ) (r R : ℕ) : ℝ := (r:ℝ) * R / (2 * ρ * (r + (R:ℝ)))

def amplitude (ρ : ℝ) (r : ℕ) (z : Field N) : ℝ := Real.sqrt (Mehler.pdf (variance ρ r) 0 z)

def mass (N : ℕ+) (r R : ℕ) : ℝ :=
  (2 * Real.sqrt ((r:ℝ) * R) / (r + (R:ℝ))) ^ Shape.d N

theorem variance_pos (hρ : 0 < ρ) (hr : 0 < r) : 0 < variance ρ r := by
  unfold variance
  positivity

theorem joint_pos (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) : 0 < joint ρ r R := by
  unfold joint
  positivity

theorem mass_pos (N : ℕ+) (hr : 0 < r) (hR : 0 < R) : 0 < mass N r R := by
  unfold mass
  positivity

theorem amplitude_pos (hρ : 0 < ρ) (hr : 0 < r) (z : Field N) : 0 < amplitude ρ r z :=
  Real.sqrt_pos.mpr (Mehler.pdf_pos (variance_pos hρ hr) 0 z)

theorem continuous_amplitude (N : ℕ+) (ρ : ℝ) (r : ℕ) :
    Continuous (amplitude (N := N) ρ r) :=
  ((Mehler.continuous_pdf (variance ρ r)).comp
    (continuous_const.prodMk (continuous_id (X := Field N)))).sqrt

theorem square (hρ : 0 < ρ) (hr : 0 < r) (z : Field N) :
    amplitude ρ r z ^ 2 = Mehler.pdf (variance ρ r) 0 z :=
  Real.sq_sqrt (Mehler.pdf_pos (variance_pos hρ hr) 0 z).le

theorem integral_square (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    (∫ z : Field N, amplitude ρ r z ^ 2) = 1 := by
  simp only [square hρ hr, Mehler.pdf_integral (variance_pos hρ hr)]

theorem integrable_square (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    Integrable (fun z : Field N => amplitude ρ r z ^ 2) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (integral_square N hρ hr))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
