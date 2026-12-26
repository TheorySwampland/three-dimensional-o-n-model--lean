module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Law
public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Ratio
public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Restriction
public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Translation
import Mathlib.Tactic

/-! The twisted affinity of the constant mode depends only on the length of the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

theorem twisted (hρ : 0 < ρ) (hr : 0 < r) (g : H N) (x : Field N) :
    (∫ z, amplitude ρ r z * amplitude ρ r (turn g x z)) =
      Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) := by
  simp only [amplitude_turn]
  exact translated hρ hr x

theorem twisted_undo (hρ : 0 < ρ) (hr : 0 < r) (g : H N) (x : Field N) :
    (∫ z, amplitude ρ r z * amplitude ρ r (undo g x z)) =
      Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) := by
  rw [← integral_turn g x, ← twisted hρ hr g x]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [undo_turn, mul_comm])

theorem twisted_affine (hρ : 0 < ρ) (hr : 0 < r) (g : H N) (x : Field N) :
    (∫ z, amplitude ρ r z * amplitude ρ r (affine g x z)) =
      Real.exp (-ρ * (∑ i, x i ^ 2) / (2 * r)) := by
  simp only [affine_eq_undo]
  exact twisted_undo hρ hr g⁻¹ x

theorem integrable_twisted (hρ : 0 < ρ) (hr : 0 < r) (g : H N) (x : Field N) :
    Integrable (fun z => amplitude ρ r z * amplitude ρ r (turn g x z)) := by
  simp only [amplitude_turn]
  exact integrable_translated hρ hr x

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
