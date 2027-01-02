module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Estimate.Decrease
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the true ratio of the terminal and starting radii the relative logarithmic gain is exactly a power. Neither radius is required to have a fixed exponential size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate

open Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open Expense (Position)
open Wedge (unit)
open scoped Classical Topology

variable {ν : State} {L r d l j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ t : ℝ}

def Limit (ν : State) (α σ : ℝ) (k : ℕ) (M N W D : ℝ) :=
  ∀ {l R L j m : ℕ} {p : Site} {B E : ℝ} {A : Reading l R},
      0 ≤ E → 0 < l → (∀ d, l ≤ d → d ≤ R → Position m j d p) →
      Sequence ν α L l R k M N W B E A →
      D*l ≤ R → ∀ h : 16*l ≤ R,
      A R h le_rfl (k+1) ≤ (B*unit ν L R)^2*((l:ℝ)/R)^σ + 11^(k+1)*E

theorem end_gain (a : Growth ν α C) (k : ℕ) :
    ∃ σ ∈ Set.Ioc (0:ℝ) 1, ∀ M N W : ℝ, 0 ≤ M → 0 ≤ N → 0 ≤ W →
      ∃ D ≥ (16:ℝ), Limit ν α σ k M N W D := by
  obtain ⟨σ,hσ,h⟩ := decrease a k (k+1) le_rfl 1 one_pos
  refine ⟨σ,hσ,fun M N W hM hN hW => ?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h M N W hM hN hW)
  refine ⟨max 16 (exp T),le_max_left ..,?_⟩
  intro l R L j m p B E A hE hl hp hA hD hR
  have h₁ := Nat.cast_pos (α := ℝ) |>.mpr hl
  have h₂ : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : T ≤ log ((R:ℝ)/l) := (le_log_iff_exp_le (by positivity)).mpr
    ((le_div_iff₀ h₁).mpr
      ((mul_le_mul_of_nonneg_right (le_max_right ..) h₁.le).trans hD))
  have hu : exp (1*log ((R:ℝ)/l))*l ≤ R := by
    rw [one_mul,exp_log (by positivity),div_mul_cancel₀ _ h₁.ne']
  have hv : exp (-σ*log ((R:ℝ)/l)) = ((l:ℝ)/R)^σ := by
    rw [rpow_def_of_pos (by positivity),log_div h₂.ne' h₁.ne',log_div h₁.ne' h₂.ne']
    congr 1
    ring
  refine (hT _ ht hE hl hp hA R hR le_rfl hu).trans_eq ?_
  rw [hv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate
end
