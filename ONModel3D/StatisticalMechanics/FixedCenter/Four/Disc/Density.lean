module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Energy
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Volume
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The joint Gaussian density depends only on the sum of squared
moduli. This gives exact rotation invariance and a uniform bound
on the density ratio for either sign of the radial lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open MeasureTheory Real
open scoped ENNReal

variable {β C δ : ℝ}

def density (β : ℝ) (q : Bool → ℂ) := ∏ p, Normal.pdf β 0 (q p)

theorem density_eq (β : ℝ) (q : Bool → ℂ) :
    density β q = ((2*Real.pi*β)⁻¹)^2 * Real.exp (-energy q / (2*β)) := by
  simp only [density, Fintype.prod_bool, Normal.pdf, sub_zero, energy]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div, ← neg_add, ← sq]

theorem measurable_density (β : ℝ) : Measurable (density β) :=
  Finset.measurable_prod _ fun _ _ =>
    (Normal.continuous_pdf_right β 0).measurable.comp (measurable_pi_apply _)

theorem row_eq (hβ : 0 < β) :
    Fill.row β = volume.withDensity fun q => ENNReal.ofReal (density β q) :=
  Stream.pi_density (d := fun _ : Bool => Normal.pdf β 0)
    (fun _ => (Normal.continuous_pdf_right β 0).measurable)
    (fun _ z => (Normal.pdf_pos hβ 0 z).le) (fun _ => Normal.gauss_eq hβ _)

theorem rotate_preserving (hβ : 0 < β) (θ : ℝ) :
    MeasurePreserving (rotate θ) (Fill.row β) (Fill.row β) := by
  rw [row_eq hβ]
  refine Normal.preserving_density (rotate_volume θ) (measurable_density β).ennreal_ofReal
    (fun q => ?_)
  rw [density_eq, density_eq, energy_rotate]

theorem density_le (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (neg : Bool) (q : Bool → ℂ) :
    density β q ≤ Real.exp (1/(2*β)) * density β (bump C δ neg q) := by
  rw [density_eq, density_eq, mul_left_comm (Real.exp _), ← Real.exp_add,
    ← add_div]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right ?_ (by positivity))) (sq_nonneg _)
  linarith only [energy_le hd hd' hs neg q]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
