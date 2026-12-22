module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Mark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The odd order is chosen so that the grid recursion has positive
gain. Reducing the moment to order three gives the desired units
on each qualifying shell, independently of the volume and sink. -/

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
open NearLeg (Scale exists_scale exists_order)

variable {b : ℕ → Site} {B m R L : ℕ} {ρ C K Z t : ℝ} {z : Site}

/-- Separated moments at one order. This condition involves no
summation over smaller radii. -/
def SeparatedBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : ℕ → Site)
    (B m : ℕ) (ρ C : ℝ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ ∀ᶠ i : ℕ in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^i) →
    ∀ᶠ p in boxes, MarkedTime (law p) (b p.1) (near (2^i)) (far B (2^i)) (shell B (2^i))
      m (extent B * 2^i) ρ
      (Z * (((↑(extent B * 2^i : ℕ) : ℝ)^ρ) * amplitude ν (2^i))^m)

theorem MarkedTime.cubic (s : Scale m ρ L K) (hm : 3 ≤ m)
    (hR : 0 < R) (ht : 0 < t) (hZ : 0 < Z)
    (h : MarkedTime ν z (near R) (far B R) (shell B R) m (extent B * R) ρ
      (Z * (((↑(extent B * R : ℕ) : ℝ)^ρ) * t)^m)) :
    Cubic ν z (near R) (far B R) (shell B R)
      (((1 + K * (L:ℝ)^((3-ρ)*m)) * (Z^(1/(m:ℝ)) * (extent B:ℝ)^3)^3) *
        ((R:ℝ)^3 * t)^3) := by
  obtain ⟨Ω,W,w,hw,hW,hmark⟩ := h
  have he : 0 < extent B := by unfold extent; omega
  have hu := s.lower (by omega : 0 < m) (Nat.mul_pos he hR) (shell_subset B R)
    ht hZ hw.mono hmark hm
  refine ⟨Ω,W,w,hw,hu.trans ?_⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (add_le_add_left hW _)
    (by positivity : 0 ≤ (Z^(1/(m:ℝ)) * (((extent B:ℝ) * R)^3 * t))^3)).trans_eq ?_
  ring

theorem cubic_of_separated (hν : IsFreeBoundaryState betaChi ν) (hm : 3 ≤ m)
    (hg : 3 < (3-ρ) * (m : ℝ)) (h : SeparatedBound ν b B m ρ C) :
    CubicBound ν b B ρ C := by
  obtain ⟨L,K,s⟩ := exists_scale hg
  obtain ⟨Z,hZ,h⟩ := h
  have he : 0 < extent B := by unfold extent; omega
  have hK := s.pos
  refine ⟨(1 + K * (L:ℝ)^((3-ρ)*m)) * (Z^(1/(m:ℝ)) * (extent B:ℝ)^3)^3,
    by positivity, ?_⟩
  filter_upwards [h] with i hi hr
  filter_upwards [hi hr] with p hp
  exact hp.cubic s hm (by positivity) (amplitude_pos hν _) hZ

/-- Select a single odd order before sending the radius to infinity.
Only the strict upper bound three on the exponent enters the grid gain. -/
theorem reverse_of_separated (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P) (hb : Remote ν b) (hρ : ρ < 3) (hC : 1 ≤ C)
    (hu : ∀ {v : ℕ} {x : Site}, (v : ℝ) ≤ ‖x‖ → P x ≤ P (Pi.single 0 (v : ℤ)))
    (hdrop : ∀ᶠ i : ℕ in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      8 * Threshold.axial ν (B*(5*2^i)) ≤ Threshold.axial ν (5*2^i))
    (hmark : ∀ m : ℕ, Odd m → 3 ≤ m → 3 < (3-ρ) * (m : ℝ) → SeparatedBound ν b B m ρ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      amplitude ν (2^i) ≤ K * P (Pi.single 0 (↑(2^i : ℕ) : ℤ)) := by
  obtain ⟨m,ho,hm,_,hg⟩ := exists_order hρ 3
  exact reverse_of_cubic hν hp hb hC hu hdrop
    (cubic_of_separated hν hm hg (hmark m ho hm hg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
