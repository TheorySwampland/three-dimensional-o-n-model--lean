module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moving a spin by a bounded number of sites costs the displacement
divided by the wall radius, times the magnetic unit at the wall.
The profile for the difference estimate can be set at the target wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Filter Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single
open Thermal.Exclusion.Wall.Prediction (pin)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Current.Lattice.Sector (Rises step_prediction)

variable {ν : State} {α C : ℝ}

private theorem leg_back (a : Growth ν α C) (R : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    leg ν r ≤ max (r:ℝ) R * (C * leg ν R) / r := by
  rcases le_total r R with hl | hl
  · rw [max_eq_right (Nat.cast_le.mpr hl)]
    exact (leg_le a hr hl).trans_eq (by ring)
  rw [max_eq_left (Nat.cast_le.mpr hl),mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hr).ne']
  exact (Real.sqrt_le_sqrt (Threshold.axial_antitone a.free hl)).trans
    (le_mul_of_one_le_left (leg_pos a.free R).le a.constant)

theorem spin_step (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B > (0:ℝ), ∃ c : ℕ, 1 ≤ c ∧ ∀ {l R : ℕ} {z : Site}, 1 ≤ l → z ∈ box l → c*l ≤ R →
      ∀ i, prediction (shift z (spin i) - spin i) R ≤ B * ((l:ℝ)/R) * leg ν R := by
  obtain ⟨α,C,a⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨D,hD,hd⟩ := center_upper a hH hp
  obtain ⟨B,hB,c,hc,h⟩ := step_prediction hν Current.bounded_twist 1 (zero_le_one (α := ℝ))
  have hC := a.constant_pos
  refine ⟨B*(D*C),by positivity,c,hc,?_⟩
  intro l R z hl hz hr i
  have hR : 1 ≤ R := (one_le_mul_of_one_le_of_one_le hc hl).trans hr
  let A := D*(C*leg ν R)
  have ha : 0 ≤ A := mul_nonneg hD.le (mul_nonneg hC.le (leg_pos hν _).le)
  let w := fun n : ℕ => max (n:ℝ) R * A / n
  have hw : Rises 1 1 w := by
    intro m n hm hn
    have hu := hm.trans hn
    unfold w
    rw [Real.rpow_one,Real.rpow_one,mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hu).ne']
    exact mul_le_mul_of_nonneg_right (max_le_max (Nat.cast_le.mpr hn) le_rfl) ha
  have hw₀ (n : ℕ) (_ : 1 ≤ n) : 0 ≤ w n := by unfold w; positivity
  have hs (n : ℕ) (hn : 1 ≤ n) : prediction (spin i) n ≤ w n :=
    (spin_upper hd hn i).trans ((mul_le_mul_of_nonneg_left (leg_back a R hn) hD.le).trans_eq
      (by unfold w A; ring))
  have ht := h (spin i) 1 l z w (coordinate_bounded 0 i) ((spin_local 1).support i) le_rfl hz
    hw hw₀ hs R (by rwa [max_eq_right hl])
  rw [Function.iterate_one,pow_one,max_eq_right hl] at ht
  have he : w R = A := by
    rw [show w R = max (R:ℝ) R * A / R from rfl,max_self,
      mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hR).ne']
  rw [he] at ht
  exact ht.trans_eq (by unfold A; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
