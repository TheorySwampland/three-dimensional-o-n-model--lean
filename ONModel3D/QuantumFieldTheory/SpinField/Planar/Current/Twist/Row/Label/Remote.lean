module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Scales
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Label

/-! The enlarged field graph is used only to specify the
entrance. Its two-label test is computed on the corresponding
physical graph, with the same residual radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Arrival (place)
open Weak (erase)
open Remote (Frame Labels)
open Jump (full)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {N s t l L B : ℕ} {ξ : ℝ} {β : Band}
    {G : NonGaussian.Bridge.Graph I E} {π : ↥(box N) → I} {S : Finset I}

theorem Scales.remote (a : Scales β ξ t)
    (hξ : 0 < ξ) (hl : 4 ≤ l) (hl' : l < L) (hL : 6 ≤ L) (hs : L*t ≤ s)
    (ha : ∀ w p, Frame G π S p w (l*s) → ∀ q, Linear.Clear (q ∘ π) w (l*s) →
      q ≤ 1 → Anchor G q (π ∘ place N w) β a.A a.b s t L)
    (hd : ∀ w p, Frame G π S p w (l*s) → (∀ x ∈ box (l*s), w+x ∈ box N) →
      ∀ z ∈ box (2*s), ∀ y, p y-z ∉ box (l*t) →
      ∀ r, 0 ≤ r → r ≤ 1 → Linear.Clear (r ∘ π) (w+z) (L*t) →
      full G r (π ∘ place N w) β s →
        a.Data G r (π ∘ place N w) z y s L) :
    Labels G π S β ξ a.cost s t l L B := by
  intro w p hp q _ hq hc P hu h hh u _ _ f _ _ Q W _ z hz y r hr _
  have ht := a.near.trans ((show a.r ≤ 12*a.r by omega).trans a.spaced)
  have hst := (Nat.mul_le_mul_right t hL).trans hs
  have h₄ := Nat.mul_le_mul_right s hl
  have h₃ : 3*s ≤ l*s := by omega

  have hclear : Linear.Clear ((Q ∘ some) ∘ π) w (4*s) := by
    have h := hc.shift (u := 0) (r := 4*s)
      (by rw [norm_zero,zero_add]; exact Nat.cast_le.mpr h₄)
    rwa [add_zero] at h
  have hr' := Remote.at_clear (hp.restrict h₄).position hclear hs hz hr
  have hy := Remote.entrance ht hl' hs hz (hp.restrict h₃).jump hr
  have he : r ∘ some ≤ q := by
    intro x
    have hx := hr.entered.decrease (some x)
    rw [Pi.mul_apply, show erase (some x) = 1 from rfl, one_mul] at hx
    exact hx
  have hn : 0 ≤ r ∘ some := fun x => hr.entered.nonnegative (some x)
  have hu' : full G (r ∘ some) P β s := by
    intro x hx v hv
    exact (Bridge.response_mono G he _ _).trans (hu x hx v hv)
  have hz' : r none = 0 := by
    rw [hr.clean, Pi.mul_apply, show erase (none : Option I) = 0 from rfl, zero_mul]
  exact Label.extend G S hh hr.entered.nonnegative hz'
    (a.labels hξ hn (he.trans hq) hst hz hu' ((ha w p hp q hc hq).mono he)
      (hd w p hp hc.room z hz y hy _ hn (he.trans hq) hr' hu'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
