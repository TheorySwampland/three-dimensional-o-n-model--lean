module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The endpoint of the aperture average is its smallest slope.
One nonnegative discrepancy controls both this variation and the
two errors relative to the measured secant on the same table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)

open Probe.Straight
open UniqueCFT.Selection.WingMotion (freeSlope)

def meanSlope (S : Finset Sweep.Site → ℝ) (p x s : ℝ) :=
  mix p (fun b => freeSlope S b s) x

def debit (S : Finset Sweep.Site → ℝ) (x : ℝ) (j : ℕ) (s : ℝ) :=
  exp x * pairLog S s + 4*Solo.error S (exp x) s +
    loss S (exp x/2) (Drift.span j) s

def remainder (S : Finset Sweep.Site → ℝ) (p z : ℝ) (j : ℕ) (s : ℝ) :=
  π⁻¹*driver S p (aperture z j) s - gap S j s + 2*debit S (aperture z j) j s

private theorem debit_bound (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16)
    (j : ℕ) (s : ℝ) :
    0 ≤ debit (entropy ν) x j s ∧
    gap (entropy ν) j s ≤ freeSlope (entropy ν) (exp x) s + debit (entropy ν) x j s := by
  have hs := Plane.strip hν
  have hv := Drift.span_mem j
  have hy := half_pos (exp_pos x)
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (exp_pos _).le (Fixed.pair_pos hν s))
      (mul_nonneg (by norm_num) (Fixed.error_pos hν hx s)))
      (loss_nonneg hs hy.le hv.1.le s)
  have hh := Solo.lower hν ⟨exp_pos _,hx⟩ s
  rw [← Side.slope_profile hs (Plane.reflection hν) hy.le] at hh
  unfold gap debit Solo.error
  linarith only [hh,secant_le hs hy.le hv.1 s]

private theorem sandwich {U V W Y E : ℝ} (h : 0 ≤ E) (hf : U ≤ V + E)
    (hv : V ≤ W) (hw : W ≤ Y) :
    0 ≤ Y - U + 2*E ∧ |W - V| ≤ Y - U + 2*E ∧
    |V - U| ≤ Y - U + 2*E ∧ |W - U| ≤ Y - U + 2*E := by
  simp only [abs_le]
  exact ⟨by linarith,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem envelope (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp (aperture z j) ≤ 1/16) (s : ℝ) :
    0 ≤ remainder (entropy ν) p z j s ∧
    |meanSlope (entropy ν) p (aperture z j) s -
      freeSlope (entropy ν) (exp (aperture z j)) s| ≤ remainder (entropy ν) p z j s ∧
    |freeSlope (entropy ν) (exp (aperture z j)) s - gap (entropy ν) j s| ≤
      remainder (entropy ν) p z j s ∧
    |meanSlope (entropy ν) p (aperture z j) s - gap (entropy ν) j s| ≤
      remainder (entropy ν) p z j s := by
  obtain ⟨he,hu⟩ := debit_bound hν hx j s
  apply sandwich he hu (Fixed.endpoint_le hν hp hx s)
  rw [Fixed.driver_eq hν hp hx,mul_add,inv_mul_cancel_left₀ pi_pos.ne']
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr pi_pos.le)
    (mul_nonneg (by positivity) (Solo.work_positive hν hp hx s)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
