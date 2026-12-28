module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Reference
import Mathlib.Tactic.Linarith

/-! Only first moments are required before the spatial recursion.
The reference used in the initial square-root estimate may be the
same finite graph as the one carrying the exterior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open NonGaussian.Qualification (amplitude amplitude_pos)

variable {s : ℕ → ℝ} {p r n : ℕ} {α K c : ℝ}

theorem lift_first (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hp : Even p) (hp' : p ≠ 0) (hs : Spatial.Scale s β K)
    (h : ∀ {r : ℕ}, 1 ≤ r → i.FirstMoment ν s K r) :
    ∃ M : ℝ, 0 < M ∧ i.Averaged ν s p M := by
  obtain ⟨A,hA,hg⟩ := Spatial.moment ht hs p (Nat.one_le_iff_ne_zero.mpr hp')
  exact i.averaged hν ht hp hp' hA (fun hr hn o =>
    hg hr (i.control hν (h hr)) hn o)

theorem amplitude_averaged (a : Growth ν α c) (ht : Current.BoundedTwist)
    (hk : 0 ≤ K) (h : Long ν 0 K) (hp : Even p) (hp' : p ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ variation.Averaged ν (amplitude ν) p M := by
  obtain ⟨B,hB,hf⟩ := first_variation a ht hk h
  have hs : Spatial.Scale (amplitude ν) (3/2 - α) B := by
    refine ⟨by linarith only [a.small], by linarith only [a.pos], a.constant.trans hB,
      fun n _ => amplitude_pos a.free n, ?_⟩
    intro m n hm hn
    exact (a.harmonic m n hm hn).trans (mul_le_mul_of_nonneg_right hB (by positivity))
  exact variation.lift_first a.free ht hp hp' hs hf

def decay (β : ℝ) (n : ℕ) := (n : ℝ) ^ (-β)

theorem decay_ratio (r n : ℕ) (β : ℝ) :
    decay β n / decay β r = ((r : ℝ) / n) ^ β := by
  simp only [decay, Real.rpow_neg (Nat.cast_nonneg _), Real.div_rpow (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), inv_div_inv]

theorem decay_scale (hβ : 2 < β) (hβ' : β < 3) (hK : 1 ≤ K) :
    Spatial.Scale (decay β) β K := by
  refine ⟨lt_trans zero_lt_two hβ, hβ', hK,
    fun n hn => Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _, ?_⟩
  intro m n _ _
  rw [decay_ratio]
  exact le_mul_of_one_le_left (by positivity) hK

/-- The first square-root estimate need only concern the single finite
graph used for the spatial recursion. -/
def SquareFirst (β K : ℝ) : Prop :=
  ∀ (o x : Site) (r n : ℕ), 1 ≤ r → 2 * r ≤ n → x ∈ move o (box n) →
    (∫ σ, square.field (Spatial.reference n o) r n o x σ ∂(Spatial.reference n o).toMeasure) ≤
      K * ((r : ℝ) / n) ^ β

theorem square_averaged (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hβ : 2 < β) (hβ' : β < 3)
    (hK : 1 ≤ K) (hf : SquareFirst β K) (hp : Even p) (hp' : p ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ square.Averaged ν (decay β) p M := by
  obtain ⟨B,hB,ha⟩ := Spatial.full_first ht hν hK
  refine square.lift_first hν ht hp hp' (decay_scale hβ hβ' hB) ?_
  intro r hr
  apply ha hr
  intro n o x hn hx
  rw [mul_div_assoc, decay_ratio]
  exact hf o x r n hr hn hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
