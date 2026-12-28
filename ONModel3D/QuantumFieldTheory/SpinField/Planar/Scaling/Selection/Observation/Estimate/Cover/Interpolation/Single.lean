module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Difference
import Mathlib.Tactic.Linarith

/-! The local cubic coefficients have the same uniform bound as
the centered differences, up to the correction in the linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward.Cubic (poly linear Regular)

variable {a : Spacing} {f : Site → ℝ} {B : ℝ}

theorem linear_le (ha : a.val ≤ 1) (hf : Regular a B 4 f) (z : Site) (i : Fin 3) :
    |linear a f z i| ≤ 2*B := by
  have h₁ := (hf.central i).bound z
  have h₃ := (((hf.central i).central i).central i).bound z
  have he : |a.val^2/6| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [show a.val^2 ≤ 1 from pow_le_one₀ a.property.le ha]
  rw [linear]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,two_mul]
  exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) he).trans h₃)

theorem single :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Spacing} {f : Site → ℝ} {B : ℝ},
      a.val ≤ 1 → Regular a B 4 f → ∀ z p, ‖p-point a z‖ ≤ 6*a.val → ∀ k ≤ 4,
        ‖iteratedFDeriv ℝ k (poly a f z) p‖ ≤ C*B := by
  obtain ⟨C,hC,h⟩ := polynomial
  refine ⟨C*2,by positivity,?_⟩
  intro a f B ha hf z p hp k hk
  have hB := hf.nonneg
  have ht : B ≤ 2*B := by linarith only [hB]
  rw [poly_eq,mul_assoc]
  refine h ha (by positivity) ((hf.bound z).trans ht) (linear_le ha hf z) ?_ ?_ hp k hk
  · intro i j
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
      ((((hf.central j).central i).bound z).trans ht)
  intro i j l
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 6)).trans
    (((((hf.central j).central i).central l).bound z).trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
