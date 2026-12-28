module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Reading
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage

/-! Two applications of the four-charge switching inequality. The
disconnected product cancels exactly in the covariance of the two
real dipoles, leaving the average of the two cross-pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge readCharge_inv freeState_ginibre)

/-- A two-site reading with the full two-component normalization. -/
def edge (ν : State) (x y : Site) : ℝ := readCharge ν (word (x,y))

theorem edge_symm (ν : State) (x y : Site) : edge ν x y = edge ν y x := by
  rw [edge, ← readCharge_inv, word, inv_div]
  rfl

variable {b : ℝ}

private theorem charge_le (hb : 0 ≤ b) (x y z w : Site) :
    readCharge (freeState b) (word (x,z) * word (y,w)) ≤
      edge (freeState b) x z * edge (freeState b) y w +
      edge (freeState b) x w * edge (freeState b) y z := by
  rw [word, word, div_mul_div_comm]
  exact Bridge.freeState_four_wick hb x y z w

theorem covariance_nonneg (hb : 0 ≤ b) (p q : Pair) : 0 ≤ covariance (freeState b) p q := by
  rw [covariance_eq, mark]
  have h := freeState_ginibre hb (NonGaussian.Dipole.local_charge (word q))
    (NonGaussian.Dipole.local_charge (word p))
  linarith only [h]

theorem wick (hb : 0 ≤ b) (p q : Pair) :
    covariance (freeState b) p q ≤
      (edge (freeState b) p.1 q.1 * edge (freeState b) p.2 q.2 +
        edge (freeState b) p.1 q.2 * edge (freeState b) p.2 q.1) / 2 := by
  have h₁ := charge_le hb q.1 p.1 q.2 p.2
  have h₂ := charge_le hb q.1 p.2 q.2 p.1
  have he : word (p.2,p.1) = (word p)⁻¹ := by rw [word, word, inv_div]
  rw [edge_symm _ q.1 p.2] at h₁
  rw [he, ← div_eq_mul_inv, edge_symm _ p.2 p.1, edge_symm _ q.1 p.1] at h₂
  rw [covariance_eq, mark]
  unfold edge at *
  simp only [Prod.mk.eta] at h₁ h₂
  linarith only [h₁, h₂]

def cross (ν : State) (z : UnitFn) (a r s : Spacing) (x y : QFTInfra.Foundation.Point 2) : ℝ :=
  (z a).val ^ 2 * edge ν (Collision.cell (mesh a r) x) (Collision.cell (mesh a s) y)

theorem value_wick (hb : 0 ≤ b) (z : UnitFn) (a r s : Spacing) (u : Shape) :
    let f := cross (freeState b) z a r s
    0 ≤ value (freeState b) z a r s u ∧ value (freeState b) z a r s u ≤
      (f u.1.1 u.2.1 * f u.1.2 u.2.2 + f u.1.1 u.2.2 * f u.1.2 u.2.1) / 2 := by
  refine ⟨mul_nonneg (by positivity) (covariance_nonneg hb _ _),
    (mul_le_mul_of_nonneg_left (wick hb (index (mesh a r) u.1) (index (mesh a s) u.2))
      (pow_nonneg (z a).property.le 4)).trans_eq ?_⟩
  simp only [cross, index]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
