module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Charging rejected records to excess likelihood and trial errors

Integration against the wall law is performed before imposing the
rejection threshold. Only the positive excess above half the threshold
needs to be paid under the independent sign law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

def excess (v t : ℝ) : ℝ := max (8 * |t| / v - 1) 0

theorem excess_nonneg (v t : ℝ) : 0 ≤ excess v t :=
  le_max_right _ _

theorem continuous_excess (v : ℝ) : Continuous (excess v) :=
  (((continuous_const.mul continuous_id.abs).div_const _).sub continuous_const).max
    continuous_const

theorem excess_lower (v t : ℝ) : 8 * |t| / v ≤ 1 + excess v t := by
  linarith [show 8 * |t| / v - 1 ≤ excess v t from le_max_left _ _]

theorem excess_split {v : ℝ} {n : ℕ} (hv : 0 < v) (hn : 1 ≤ n) (f d : ℝ) :
    excess v (f + d) ≤ (8 * |f| / v) ^ n + 8 * |d| / v := by
  have hf : 0 ≤ 8 * |f| / v := by positivity
  have hd : 0 ≤ 8 * |d| / v := by positivity
  have ht : 8 * |f + d| / v ≤ 8 * |f| / v + 8 * |d| / v := by
    rw [← add_div,← mul_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) hv.le
  refine max_le ?_ (add_nonneg (pow_nonneg hf n) hd)
  rcases le_total (8 * |f| / v) 1 with h|h
  · linarith [pow_nonneg hf n]
  · linarith [show 8 * |f| / v ≤ (8 * |f| / v) ^ n by
      simpa only [pow_one] using pow_le_pow_right₀ h hn]

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (Q : Finset Site) (v : ℝ)

/-- Mean excess of the likelihood with the additional wall pinned. -/
def wallExcess : ℝ :=
  ∫ x, excess v (evidence ν X U (J ∪ Q) D A (fill Q (p,x)) - 1)
    ∂reading ν X U J D ∅ p Q

theorem wallExcess_nonneg : 0 ≤ wallExcess ν X U J D A p Q v :=
  integral_nonneg fun _ => excess_nonneg _ _

theorem integrable_wallExcess :
    Integrable (fun x => excess v (evidence ν X U (J ∪ Q) D A (fill Q (p,x)) - 1))
      (reading ν X U J D ∅ p Q) :=
  ((continuous_excess v).comp
    ((continuous_evidence_next ν X U J D A p Q).sub continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem wallExcess_lower :
    8 * deviation ν X U J D A p Q / v ≤ 1 + wallExcess ν X U J D A p Q v := by
  let t := fun x => evidence ν X U (J ∪ Q) D A (fill Q (p,x)) - 1
  let μ := reading ν X U J D ∅ p Q
  have hc : Continuous t := (continuous_evidence_next ..).sub continuous_const
  have hi : Integrable (fun x => 8 * |t x| / v) μ :=
    ((continuous_const.mul hc.abs).div_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : Integrable (fun x => excess v (t x)) μ := integrable_wallExcess ..
  have ht : (∫ x, 8 * |t x| / v ∂μ) ≤ ∫ x, (1 + excess v (t x)) ∂μ :=
    integral_mono hi ((integrable_const 1).add hi') fun x => excess_lower v (t x)
  rw [integral_div,integral_const_mul,integral_add (integrable_const _) hi',
    integral_const,probReal_univ,one_smul] at ht
  exact ht

variable (j : Tag)

/-- One wall test and both signal coordinates. -/
def totalExcess : ℝ :=
  wallExcess ν X U J D A p Q v + excess v (innovation ν X U J D A p j 0) +
    excess v (innovation ν X U J D A p j 1)

theorem totalExcess_nonneg : 0 ≤ totalExcess ν X U J D A p Q v j :=
  add_nonneg (add_nonneg (wallExcess_nonneg ..) (excess_nonneg ..)) (excess_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
