module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
import Mathlib.Tactic.Positivity

/-! Reverse comparison at a charge record. The only time estimate in
this deduction is cubic, in units of the volume times the charge
amplitude on that same record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

open Qualification (amplitude amplitude_pos)

variable {B : ℕ} {C ρ : ℝ} {b : ℕ → Site}

/-- Third-moment estimate for the two indicated windows of each
qualifying shell. The radii used on the right are the actual inner
record radii. -/
def CubicBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : ℕ → Site)
    (B : ℕ) (ρ C : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^i) →
    ∀ᶠ p in boxes, Cubic (law p) (b p.1) (near (2^i)) (far B (2^i)) (shell B (2^i))
      (M * (((↑(2^i : ℕ) : ℝ)^3) * amplitude ν (2^i))^3)

private theorem coord_le_norm {r : ℕ} {x : Site} (h : r ≤ (x 0).natAbs) :
    (r : ℝ) ≤ ‖x‖ := by
  refine (Nat.cast_le.mpr h).trans ?_
  simpa [Int.norm_eq_abs] using norm_le_pi_norm x 0

/-- Apply the downward comparison only at radii satisfying the
prescribed charge record condition. -/
theorem reverse_of_cubic (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P)
    (hb : Remote ν b) (hC : 1 ≤ C)
    (hdrop : ∀ᶠ i : ℕ in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      8 * Threshold.axial ν (B*(5*2^i)) ≤ Threshold.axial ν (5*2^i))
    (h₃ : CubicBound ν b B ρ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      amplitude ν (2^i) ≤ K * P (Pi.single 0 (↑(2^i : ℕ) : ℤ)) := by
  obtain ⟨c,hc,hk⟩ := kernel_lower hν (Charge.axial_le_kernel hν) ρ hC B
  obtain ⟨M,hM,hT⟩ := h₃
  refine ⟨cost c M, cost_pos hc hM, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hdrop, hT] with i hi hd ht hr
  refine reverse_window hb hν hp Finset.subset_union_left Finset.subset_union_right
    (N := (↑(2^i : ℕ) : ℝ)^3) (by positivity) (amplitude_pos hν _) (hp.pos _).le hc hM
    (by simp [near_card]) (by simp [far_card])
    (shell_card B (2^i)) (fun _ hx => hp.le_axis (coord_le_norm (shell_le hx))) ?_ ?_
    (hk i hi hr) (ht hr)
  · intro x hx y hy
    have hl := coord_le_norm ((Nat.le_add_left _ _).trans (cross hx hy).1)
    exact ⟨hp.le_axis (by rwa [norm_sub_rev]), hp.le_axis hl⟩
  · exact fun _ hx _ hy => cross_magnetic hν (fun _ => Charge.twoPoint_axis_le hν le_rfl)
      (hd hr) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
