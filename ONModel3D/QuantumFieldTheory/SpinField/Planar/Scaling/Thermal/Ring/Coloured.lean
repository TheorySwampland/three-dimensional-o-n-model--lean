module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
import Mathlib.Tactic.Linarith

/-! The same thermal growth estimate that controls the mass window gives
all critical moment constants for the annular two-colour experiment.
The full spin marginal and both bond families stay in the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical NonGaussian StatisticalMechanics.PhaseDiagram MeasureTheory Filter
open NonGaussian.Threshold (betaChi_pos)
open Exclusion (Belt)
open Exclusion.Delete (law belt)
open Exclusion.Delete.Bond (Sample)
open scoped Topology

namespace Reheat

variable {η c C : ℝ} {B K : ℕ}

theorem Growth.regular (hg : Growth η c C) (hc : 0 < c) (R : ℕ) :
    Charge.Regular (boxSum (XY.freeState betaChi)) (3/2 + η) c⁻¹ R := by
  intro r hr hR
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hR' : (0 : ℝ) < R := hr'.trans_le (Nat.cast_le.mpr hR)
  have he := hg betaChi ⟨(half_lt_self betaChi_pos).le, le_rfl⟩ r R hr hR
    (by rw [m_betaChi, mul_zero]; exact zero_le_one)
  rw [← inv_div, Real.inv_rpow (by positivity), ← mul_inv, le_inv_mul_iff₀ (by positivity)]
  exact he.1

/-- The auxiliary constants in the belt are fixed by the measured
exponents and the standard curvature. -/
def Growth.coloured (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (ht : Current.BoundedTwist) (hB : 8 < B) (hK : 256 ≤ K) : Belt Sample B K :=
  belt hB hK (show 0 < 3/2 + η by positivity) (hg.regular hc) ht

theorem Growth.exists_belt (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (ht : Current.BoundedTwist) (hB : 8 < B) (hK : 256 ≤ K) :
    ∃ v : Belt Sample B K, v.spin = Prod.fst ∧
      ∀ n, v.law n = Exclusion.Delete.law K (Ring.radius B K n) :=
  ⟨hg.coloured hη hc ht hB hK, rfl, fun _ => rfl⟩

end Reheat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
