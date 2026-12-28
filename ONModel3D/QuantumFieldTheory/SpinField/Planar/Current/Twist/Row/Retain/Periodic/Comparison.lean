module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Region

/-! The clean region can have any lattice center. Work in its
translated chart to obtain the same loss bound without an assumption
on the distance of the chart center from the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic

open StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian Bridge
open Prediction (region mem_region region_mono)
open NonGaussian.Threshold (free_at_chi axial axial_antitone)
open Region (place)

variable {P : Side} {q : Cube P → ℝ} {s M : ℕ}

theorem comparison (o : Cube P) (z : Site) (hp : 2*s < P.val) (hq : q ≤ 1) :
    Displace.Comparison (Region.graph P) q (place o) Label.critical (region z s) := by
  intro w R t ht hw u hu hu' hf x hx y hy
  have he {x : Site} {r : ℕ} : x ∈ region (w-z) r ↔ x+z ∈ region w r := by
    rw [mem_region,mem_region,show x-(w-z) = x+z-w by abel]
  have hs : region (w-z) R ⊆ box s := by
    intro v hv
    simpa only [add_sub_cancel_right] using mem_region.mp (hw (he.mp hv))
  have hc (v) (hv : v ∈ region (w-z) R) : u (place (place o z) v) = 1 := by
    rw [← Region.place_add]
    exact hf _ (he.mp hv)
  have hs' (a) (ha : a ∈ region w (3*t)) : a-z ∈ region (w-z) (3*t) := by
    rw [he,sub_add_cancel]
    exact ha
  have h := Displace.Comparison.periodic (place o z) hp hq (w-z) R t ht hs u hu hu' hc
    _ (hs' x hx) _ (hs' y hy)
  rw [sub_sub_sub_cancel_right,← Region.place_add,← Region.place_add,
    sub_add_cancel,sub_add_cancel] at h
  exact h

/-- A single enlargement works for every radius. Only the sites
in the enlarged chart need to retain unit clock. -/
theorem lower :
    ∃ L : ℕ, 6 ≤ L ∧ ∀ M ≥ L, ∀ s : ℕ, 0 < s → ∀ P : Side, 2*(M*s) < P.val →
      ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ), 0 ≤ q → q ≤ 1 →
      (∀ x ∈ region z (M*s), q (place o x) = 1) →
      ∀ x ∈ region z s, ∀ y ∈ region z s,
        twoPoint law (x-y) / 2 ≤ response (Region.graph P) q (place o x) (place o y) := by
  obtain ⟨k,hk⟩ := Prediction.shrink free_at_chi
  refine ⟨max 6 k,le_max_left ..,?_⟩
  intro M hM s hs P hp o z q hq hu hf x hx y hy
  have hm : 6*s ≤ M*s := Nat.mul_le_mul_right _ ((le_max_left ..).trans hM)
  have hw := region_mono z (show s ≤ 3*s by omega)
  have h := comparison o z hp hu z (M*s) s hm (Finset.Subset.refl _) q hq le_rfl hf
    y (hw hy) x (hw hx)
  rw [response_comm] at h
  change twoPoint law (x-y) ≤ _ + 12 * axial law (M*s) at h
  have hax := (hk.2 s hs).trans
    (Prediction.inner_lower free_at_chi (mem_region.mp hy) (mem_region.mp hx))
  have ha := axial_antitone free_at_chi
    (Nat.mul_le_mul_right s ((le_max_right 6 k).trans hM))
  have hn := NonGaussian.Threshold.axial_nonneg free_at_chi (M*s)
  linarith only [h,hax,ha,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
