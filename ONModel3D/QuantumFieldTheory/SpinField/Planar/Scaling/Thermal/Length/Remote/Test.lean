module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Frame

/-! The test at the specified smaller radius. Only that radius
appears in the test. Its source and remaining physical radii are
those at the entrance of the outer path. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (place)
open Current.Twist.Row.Jump (tile mean)
open Weak (target ghost erase level)
open Weak.Choose (At)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {N s t l L : ℕ} {β h K : ℝ}

def Test (G : NonGaussian.Bridge.Graph I E) (π : ↥(box N) → I) (S : Finset I)
    (β K : ℝ) (l t : ℕ) : Prop :=
  ∀ w p, Frame G π S p w (l*t) → ∀ q : I → ℝ, 0 ≤ q → q ≤ 1 →
    Linear.Clear (q ∘ π) w (l*t) → ∀ y, p y ∉ box (l*t) →
      Source.Field G q y S (fun i => p i ∈ box t) (fun i => p i ∈ box (3*t)) (level β t)
        (K * mean G q (π ∘ place N w) (box (3*t)) y)

variable {G : NonGaussian.Bridge.Graph I E} {π : ↥(box N) → I} {S : Finset I}
    {p : I → Site} {w z : Site} {y : I} {q r : Option I → ℝ} {hh : 0 ≤ h}

theorem Test.field (u : Test G π S β K l t) (ht : 1 ≤ t)
    (hl : l < L) (hs : L*t ≤ s) (hz : z ∈ box (2*s))
    (hp : Frame G π S p w (4*s)) (hu : q ∘ some ≤ 1)
    (hc : Linear.Clear ((q ∘ some) ∘ π) w (4*s))
    (ha : At (ghost G S hh) (erase*q) none (target p z (L*t)) (some y) r) :
    Source.Field G (r ∘ some) y S (fun i => p i-z ∈ box t) (fun i => p i-z ∈ box (3*t))
      (level β t) (K * mean G (r ∘ some) (π ∘ place N w) (tile t z) y) := by
  have hd : ‖z‖ + (↑(l*t:ℕ):ℝ) ≤ ↑(4*s:ℕ) := by
    have hh' := (Nat.mul_le_mul_right t hl.le).trans hs
    exact (add_le_add (mem_box_norm.mp hz) le_rfl).trans
      (by exact_mod_cast (show 2*s+l*t ≤ 4*s by omega))
  have hc' := at_clear hp.position hc hs hz ha
  have hc'' : Linear.Clear ((r ∘ some) ∘ π) (w+z) (l*t) := by
    have hm := hc'.shift (u := 0) (r := l*t)
      (by rw [norm_zero,zero_add]; exact Nat.cast_le.mpr (Nat.mul_le_mul_right t hl.le))
    rwa [add_zero] at hm
  have hr (i : I) : r (some i) ≤ q (some i) := by
    have he := ha.entered.decrease (some i)
    rwa [Pi.mul_apply,show erase (some i) = 1 from rfl,one_mul] at he
  rw [tile_mean]
  exact u _ _ (hp.shift hd) _ (fun i => ha.entered.nonnegative (some i))
    (fun i => (hr i).trans (hu i)) hc'' y
    (entrance ht hl hs hz (hp.restrict (show 3*s ≤ 4*s by omega)).jump ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
