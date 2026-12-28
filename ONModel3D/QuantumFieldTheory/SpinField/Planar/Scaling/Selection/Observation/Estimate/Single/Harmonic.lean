module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Turn the finite wired rates into a bound on the measured ratio of
the second and first harmonics. The reference volume is the free cube
used by the prediction seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open NonGaussian (betaChi)
open Recovery.Layer.Match (VectorTest first_on response)

variable {μ ν : State} {α C K H L : ℝ} {l d R : ℕ} {X : Fin 2 → Observable}

theorem origin (D : Finset Site) : move 0 D = D := by
  ext x
  simpa using mem_move (Λ := D) 0 x

theorem reference (hν : IsFreeBoundaryState betaChi ν) (hR : 1 ≤ R) :
    FreeReference ν (freeCube R) (box (R-1)) := by
  rw [freeCube, ← ContactGrid.aligned_exterior]
  exact FreeReference.local_free hν (freeCube_interior hR (Nat.sub_le _ _))

def penalty (C H : ℝ) := 18 * H * C * (16384 * C^2)

theorem rates (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (box d)) (hH : 0 ≤ H)
    (h : 16*K^2*C ≤ (d:ℝ)/l) (h₁ : FirstRate ν 0 l d K) (h₂ : SecondRate ν 0 l d H) :
    let t := harmonic betaChi μ (box d) (box l)
    0 < t 1 ∧ t 1 ≤ 1/8 ∧ 4*t 1 ≤ K * leg ν d / leg ν l ∧
      18 * t 2 / t 1 ≤ penalty C H * price ν α l d := by
  intro t
  have hu : FreeReference ν μ (move 0 (box d)) := by rwa [origin]
  have hi := h₁.actual μ hd
  have hj := h₂.actual μ hd
  have ht := first_pos a hl hd hu
  rw [origin, origin] at hi hj ht
  have hs : t 1 ≤ 1/8 := by
    unfold t
    linarith only [hi, Recovery.Layer.Match.first_small a hl hd h]
  have hw : leg ν d / leg ν l ≤ 16384 * C^2 * t 1 := by
    simpa only [origin] using first_lower a hl hd hu (by simpa only [origin] using hs)
  refine ⟨ht,hs,hi,?_⟩
  rw [div_le_iff₀ ht]
  have hp := price_pos a.free α hl (hl.trans hd)
  have hc := a.constant_pos
  refine (mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left
    (charge_le a hl hd) hH)) (by norm_num : (0:ℝ) ≤ 18)).trans ?_
  unfold penalty
  exact (le_of_eq (by ring : 18 * (H * (C * (leg ν d / leg ν l) * price ν α l d)) =
    (18 * H * C * price ν α l d) * (leg ν d / leg ν l))).trans
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring))

theorem numerator (hμ : FreeReference ν μ (box d)) (hd : l ≤ d)
    (hs : harmonic betaChi μ (box d) (box l) 1 ≤ 1/8)
    (hu : 4 * harmonic betaChi μ (box d) (box l) 1 ≤ K)
    (hx : VectorTest (box l) X) (hL : 0 ≤ L) (hb : ∀ σ, |X 0 σ| ≤ L) :
    |response betaChi (box d) X| ≤ L * K := by
  have ha := Critical.Cut.box_subset hd
  rw [response,first_on (hμ.inside _ ha).window ha (hx.continuous 0) (hx.support 0)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (integrable_const (L*K)) (.of_forall fun σ => ?_)).trans_eq (by simp)
  dsimp only
  rw [abs_mul]
  exact mul_le_mul (hb _) ((hμ.wire_le ha hs _ _).trans hu) (abs_nonneg _) hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
