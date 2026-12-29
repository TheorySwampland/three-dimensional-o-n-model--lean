module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Read.Definition
public import UniqueCFT.Entropy.Contact.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One lattice placement for all interior probes at a moving disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

private theorem pick (S : Finset Sweep.Site → ℝ) (r l k : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ ω : Circle × ℂ, ω.2 ∈ cell ∧
      sampleContact S r l k ω < contact S r l k + ε := by
  by_contra! hn
  have hi := integral_mono_ae (integrable_const (μ := Sweep.law) (contact S r l k + ε))
    (sampleContact_integrable S r l k) (ae_mem_cell.mono fun ω hω => hn ω hω)
  rw [integral_const, probReal_univ, one_smul, ← contact_eq_integral] at hi
  exact (lt_add_of_pos_right _ he).not_ge hi

/-- Return from relative arm lengths to physical lengths held fixed
while the common radius varies. -/
theorem contact_limit (hν : IsFreeBoundaryState betaChi ν)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (entropy ν) t U x e)
    (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun i => contact (entropy ν) (exp (t i) * exp (x i))
      (exp (t i) * (u * exp s)) (exp (t i) * (v * exp s))) U
      (𝓝 (e u + e v - e (u+v))) := by
  let a (w : ℝ) (i : ℕ) := w * exp s / exp (x i)
  have ha (w : ℝ) : Tendsto (a w) U (𝓝 w) := by
    have h := (tendsto_const_nhds (x := w * exp s)).div hx.rexp (exp_pos s).ne'
    rwa [mul_div_cancel_right₀ _ (exp_pos s).ne'] at h
  have h := ((he hu _ (ha u)).add (he hv _ (ha v))).sub
    (he (add_pos hu hv) _ ((ha u).add (ha v)))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  rw [← Window.Pulse.Tube.contact_eq (Plane.strip hν)
    (show 0 ≤ a u i by unfold a; positivity) (show 0 ≤ a v i by unfold a; positivity)]
  simp only [a, exp_add, mul_assoc, mul_div_cancel₀ _ (exp_pos _).ne']

theorem select (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (entropy ν) t U x e)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ δ > (0:ℝ), ∀ᶠ i in U,
        sampleContact (entropy ν) (exp (t i)*exp (x i)) (exp (t i)*(u*exp s))
          (exp (t i)*(v*exp s)) (ω i) < e u + e v - e (u+v) + δ := by
  choose ω hω hw using fun i : ℕ => pick (entropy ν) (exp (t i)*exp (x i))
    (exp (t i)*(u*exp s)) (exp (t i)*(v*exp s))
    (show 0 < 1 / ((i:ℝ)+1) by positivity)
  refine ⟨ω,hω,fun δ hδ => ?_⟩
  have h := (contact_limit hν hx he hu hv).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU)
  rw [add_zero] at h
  exact (h.eventually_lt_const (lt_add_of_pos_right _ hδ)).mono fun i hi => (hw i).trans hi

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
