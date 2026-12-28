module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

/-! The two-scale recursion on a fixed physical graph, including
its actual field attachment sites. The smaller test is taken in
the same volume and uses the same enlargement factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant)
open Critical.Drop (axial)
open Arrival (place)
open NonGaussian.Bridge (freeGraph response)
open Weak (ghost level target)
open Weak.Choose (width)
open Weak.Lower (portion)
open Current.Twist.Row.Jump (ceiling estimate full)

variable {I : Type} [Fintype I] [DecidableEq I] {β : Band} {c ξ K H : ℝ}
    {s t N l L B M : ℕ}

theorem Scale.jump (a : Scale L B M) (hL : 6 ≤ L) (hl : 4 ≤ l) (hl' : l < L) (ht : 1 ≤ t)
    (hs : M*t ≤ s) (hw : width L * t ≤ s) (hi : Inner β c t) (hc : 0 < c)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hH : 0 < H) (hK : 0 ≤ K)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (hy : 2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β s)
    (π : ↥(box N) → I) (S : Finset I) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) π
    (∀ w p, Frame G π S p w (l*s) → ∀ q : I → ℝ, q ≤ 1 →
      Linear.Clear (q ∘ π) w (l*s) → full G q (π ∘ place N w) β s) →
    Labels G π S β ξ H s t l L B → Test G π S β K l t →
    Test G π S β (ceiling (portion B) (factor c) ξ H K L s t) l s := by
  intro G hfull hlabel htest w p hp q hq hQ hclear x hx h hh u hv hv' f hf hf' hcap
  let P := π ∘ place N w
  let Q := Source.table q u
  have h₀ := in_band β.property
  have h₁ := Nat.mul_le_mul_right s hl
  have h₂ : 3*s ≤ l*s := by omega
  have hc' : Linear.Clear (q ∘ π) w (4*s) := by
    have hm := hclear.shift (u := 0) (r := 4*s)
      (by rw [norm_zero,zero_add]; exact Nat.cast_le.mpr h₁)
    rwa [add_zero] at hm
  have hW := hfull w p hp q hQ hclear
  have hV (i : Site) (hi : i ∈ box (3*s)) :
      response (ghost G S hh) Q (some (P i)) none ≤ f := by
    refine hcap _ ?_
    change p (π (place N w i)) ∈ box (3*s)
    rwa [subset_position (hp.restrict h₁).position hc' hi]
  have hq' : 0 ≤ Q := Source.table_nonneg hq hv.le
  have htested := a.tested (π := π) (q := Q) hL hl' ht hs hi hc he hc' S hh hq' hv
    hQ hf.le hf' (hp.restrict h₁) htest hW hV
    (hlabel w p hp q hq hQ hclear hW h hh u hv hv' f hf hf' hcap)
  have hA : p x ∉ box (3*s) := fun hm => hx (Critical.Cut.box_subset h₂ hm)
  have hB := (Nat.mul_le_mul_right t a.room).trans hs
  have h₃ : target p 0 s = Source.physical (fun i => p i ∈ box s) := by
    funext i
    cases i <;> simp [target,Source.physical]
  rw [← h₃]
  exact estimate G S hh P p x Q h₀ ht hL hw a.six a.paid hB (short h₀ a.six π hc')
    (factor_pos hc) hH hK hξ hu hy hq' hv hv' hf hf' hA
    (hp.restrict (by omega : 2*s ≤ l*s)).jump hV hW htested

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
