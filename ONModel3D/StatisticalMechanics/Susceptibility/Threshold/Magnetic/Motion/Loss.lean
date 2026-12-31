module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Center

/-! Combine the two pair displacements and the single mean correction
at a common radius. The mirror bound can be supplied independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Planar.Stress.Fixed Planar.Stress.Fixed.Construction
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Posterior (Local)
open Planar.Scaling.Thermal hiding rate
open Detect (Row freeCube)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide
open scoped Topology ENNReal

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r l R n s a b : ℕ} {i : Fin 2} {u : Site}

theorem loss {B : ℝ} (hν : Row β ν) (h : Cost ν n r R s B) (hB : 0 ≤ B)
    (hr : 1 ≤ r) (hl : 2*r ≤ l) (hR : r+l ≤ R) (hs : 8*R ≤ s)
    (ha : a ≤ n) (hb : b ≤ n) (ho : Odd (a+b)) :
    mirror ν (skew (pair ν r r a b)) s ≤
      mirror ν (skew (Magnetic.separated ν r l a b)) s +
        (4 + 2*fee n 1) * (3*rate*R/s) * B := by
  have hL := h l hR a b ha hb ho
  have hS := h r (by omega) a b ha hb ho
  have hc := center_cost hν h hr hR hs ha hb ho
  have hw := move_cost hν (by omega : r ≤ l-r) (by omega : 8*(r+(l-r+r)) ≤ s)
    (by omega) a b
  rw [Nat.sub_add_cancel (by omega : r ≤ l)] at hw
  have ht := rate_pos
  have he {u : ℕ} (hu : u ≤ R) {z : ℝ} (hz : 0 ≤ z) (hg : z ≤ B) :
      3*rate*u/s * z ≤ 3*rate*R/s * B := by
    refine mul_le_mul ?_ hg hz (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity)) (by positivity)
  have h₁ := he (by omega : r ≤ R) (mirror_nonneg ..) hL
  have h₂ := he (by omega : l ≤ R) (mirror_nonneg ..) hS
  have h₃ := mul_le_mul_of_nonneg_left (he (by omega : l ≤ R) hB le_rfl) (fee_pos n 1).le
  linarith only [hw, hc, h₁, h₂, h₃]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion
end
