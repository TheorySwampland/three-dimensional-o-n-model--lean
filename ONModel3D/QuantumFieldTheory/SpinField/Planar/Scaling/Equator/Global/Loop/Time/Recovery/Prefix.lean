module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The angular derivative is ordered on the full open aperture.
The price for accessing a smaller angle is the inverse of the
power mass of the corresponding interval. -/

public section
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

open Potential.Power (probability)

theorem relative (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hu : u ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    u^p * |freeSlope (entropy ν) (exp x * u) s - freeSlope (entropy ν) (exp x) s| ≤
      meanSlope (entropy ν) p x s - freeSlope (entropy ν) (exp x) s := by
  let _ := probability hp
  have hr := Fixed.order hν s
  have hi := Solo.Reserve.slope_integrable hν hp hx s
  have hc := integrable_const (μ := Potential.Power.law p) (freeSlope (entropy ν) (exp x) s)
  have hn : ∀ v ∈ Ioc (0:ℝ) 1, 0 ≤ freeSlope (entropy ν) (exp x * v) s -
      freeSlope (entropy ν) (exp x) s :=
    fun v hv => sub_nonneg.mpr (hr (time_aperture hx hv) ⟨exp_pos _,hx⟩
      (mul_le_of_le_one_right (exp_pos _).le hv.2))
  have h := Fixed.prefix hp hu (hi.sub hc) hn fun v hv w hw hvw =>
    sub_le_sub (hr (time_aperture hx hv) (time_aperture hx hw)
      (mul_le_mul_of_nonneg_left hvw (exp_pos _).le)) le_rfl
  rw [abs_of_nonneg (hn u hu)]
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi hc,integral_const,probReal_univ,one_smul] at h
  exact h

theorem relative_le (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp (aperture z j) ≤ 1/16) (hu : u ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    u^p * |freeSlope (entropy ν) (exp (aperture z j) * u) s -
      freeSlope (entropy ν) (exp (aperture z j)) s| ≤ remainder (entropy ν) p z j s :=
  (relative hν hp hx hu s).trans ((le_abs_self _).trans (envelope hν hp hx s).2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
