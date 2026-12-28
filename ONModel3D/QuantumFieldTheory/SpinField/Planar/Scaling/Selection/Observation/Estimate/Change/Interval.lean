module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Chain

/-! # The lattice comparison on all occupied time intervals -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open scoped Topology

variable {ν : Law} {U : Network} {A α κ C ξ : ℝ}

/-- On any time interval of radius C t^ξ the two original mesh
readings can be compared directly on the wall of the second time. -/
def Interval (V : ℝ → Raw) (α κ ξ : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
    ∀ s : ℝ, |s-t| ≤ C * t^ξ →
      16 * total (V t - V s) (terminal s) ≤ reportScale α κ (terminal t)^ε

theorem Steps.interval (hs : Steps U (reportScale α κ) A) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hη : ξ < 1/200 * (α/20) * κ)
    (hv : ∀ᶠ n in atTop, TensorData (reading U (reportScale α κ) A n)) :
    Interval (fun t => reading U (reportScale α κ) A (terminal t)) α κ ξ := by
  intro C hC
  obtain ⟨δ,G,τ,hδ,hG,hτ,hh⟩ := hs
  obtain ⟨ε,hε,he⟩ := span_power hC hξ hp hη hδ hG hτ
  have ht : Tendsto (fun t : ℝ => terminal (t/2)) atTop atTop :=
    tendsto_terminal.comp (tendsto_id.atTop_div_const (by norm_num))
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht.eventually (eventually_forall_ge_atTop.mpr (hv.and hh)),
    ht.eventually_gt_atTop 0,eventually_ge_atTop (0:ℝ),time_range hξ' C,he]
    with t hg hn ht₀ hr ht' s hs
  let n := min (terminal t) (terminal s)
  let m := max (terminal t) (terminal s)
  let f (i : ℕ) := reading U (reportScale α κ) A i
  obtain ⟨hlo,hup⟩ := hr s hs
  have hlo' : 0 < n := hn.trans_le hlo
  have h₁ : (terminal s:ℝ) ≤ span C ξ t * n :=
    (Nat.cast_le.mpr (le_max_right ..)).trans hup
  have h₂ : (m:ℝ) ≤ span C ξ t * terminal s :=
    hup.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right ..))
      (zero_le_one.trans (span_one hC ht₀ ξ)))
  have hv' := Real.rpow_le_rpow (reportScale_pos α κ n).le
    (decreasing hp.alpha hp.kappa hn hlo) hδ.le
  have hT := span_one hC ht₀ ξ
  have hT' := zero_lt_one.trans_le hT
  have hsmall := (mul_le_mul_of_nonneg_left hv' hT'.le).trans ht'.1
  have hf : total (f (terminal t) - f (terminal s)) (terminal s) =
      total (f m - f n) (terminal s) := by
    rcases le_total (terminal s) (terminal t) with h|h
    · simp only [n,m,min_eq_right h,max_eq_left h]
    simp only [n,m,min_eq_left h,max_eq_right h]
    exact total_comm ..
  change 16 * total (f (terminal t) - f (terminal s)) (terminal s) ≤ _
  rw [hf]
  have hmn : n ≤ m := (min_le_left ..).trans (le_max_left ..)
  have hstep := chain (U := U) (A := A) hp hδ hG hlo' hmn
    (fun i hi => (hg i (hlo.trans hi)).1) (fun i hi => (hg i (hlo.trans hi)).2)
    hT hup h₁ h₂ hsmall
  exact (mul_le_mul_of_nonneg_left
    (hstep.trans (mul_le_mul_of_nonneg_left hv' (by positivity))) (by norm_num)).trans ht'.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
