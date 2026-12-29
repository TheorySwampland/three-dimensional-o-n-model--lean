module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rows
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Secant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional finite-arm lower bounds from the measured spatial schedules. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p M C : ℝ}

variable {h₀ : ℝ}

def Schedules (α h₀ z : ℝ) (e : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ n : ℕ, let h : ℝ := (1/2:ℝ)^n; h ≤ h₀ → Word.Step α z e A h

theorem ArmLimit.nonneg {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {e : ℝ → ℝ}
    (h : ArmLimit (entropy ν) t U x e) (hν : IsFreeBoundaryState betaChi ν)
    (v : ℝ) (hv : 0 < v) : 0 ≤ e v := by
  refine ge_of_tendsto (h hv (fun _ => v) tendsto_const_nhds) (.of_forall fun i => ?_)
  simpa only [zero_mul] using (le_div_iff₀ hv).mp
    (Probe.Straight.Edge.arm_bounds (Plane.strip hν) hv (t i+x i)).1

theorem of_schedules (hν : IsFreeBoundaryState betaChi ν)
    (ha : α ∈ Ioo (0:ℝ) (1/64)) (hh : 0 < h₀) (hc : 0 ≤ C)
    (hr : Rows (entropy ν) α p M C (Schedules α h₀)) : Late (entropy ν) α p M := by
  refine late_of_rows hν ha.1 (lt_min hh (by norm_num : (0:ℝ) < 1/128)) (C := 5*C) ?_
  intro t ht hm
  obtain ⟨τ,U,hs⟩ := hr t ht hm
  refine ⟨τ,U,?_⟩
  filter_upwards [hs] with s hs
  intro z hz x hx e he n h hn
  have hb := (hs z hz x hx e he n (le_min_iff.mp hn).1).bound ha
    ⟨by positivity,(le_min_iff.mp hn).2⟩ (by positivity) (he.nonneg hν)
  rw [mul_assoc 5 C]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
