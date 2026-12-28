module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Three
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word

/-! A single reflected copy controls all neutral words on the
small tile in the identified graph. The same enlarged region supplies
the two ordinary estimates and the bound for three marked points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Jump (tile tile_subset tile_card tile_size)
open Diagonal (Local)
open NonGaussian.Qualification (amplitude)
open Weak (level)
open Arrival (place)

open Weak.Word (Copy)
open NonGaussian.Threshold (axial)
open NonGaussian.NearLeg (width)
open Arrival (four)
open Scaling.Collision (State)
open Ring.Patch (oneRoot)

structure Mirrored {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (ν : State)
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (z : Site) (t : ℕ) (ρ K C : ℝ) : Prop where
  full : ∀ x ∈ tile t z, q (P x) = 1
  lower : ∀ x ∈ tile t z, ∀ y ∈ tile t z, twoPoint ν (x-y)/2 ≤ response G q (P x) (P y)
  upper : ∀ x ∈ tile t z, ∀ y ∈ tile t z, response G q (P x) (P y) ≤ 2 * twoPoint ν (x-y)
  three : ∀ (j r : ℕ), 72*2^j ≤ r → r ≤ t →
    ∀ x ∈ tile t z, ∀ a ∈ tile t z, ∀ e ∈ tile t z,
      (2:ℝ)^j ≤ dist x a → 112*(r:ℝ) ≤ dist x e →
      four G (P x) (P x) (P a) (P e) q ≤ K * width ν ρ j * axial ν (6*r)
  copy : Copy ν G q P (tile t z) (18*t) C

theorem mirrored (ht : Current.BoundedTwist) :
    ∃ l₀ ≥ (20:ℕ), ∃ L₀ ≥ (12:ℕ), ∃ C ≥ (1:ℝ), ∀ {ρ : ℝ}, 2 ≤ ρ → ρ < 3 →
    ∃ K ≥ (1:ℝ), ∀ (β : Band) (n : ℕ), Weak.Peak β n →
    ∀ (t : ℕ), 1 ≤ t → ∀ N l L : ℕ, l₀ ≤ l → L₀ ≤ L → L*t ≤ 2^n →
    ∀ (R : Finset ↥(box N)), R.Nontrivial → ∀ S : Finset (Option ↥(box N)),
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R)
    ∀ w f, Remote.Frame G (oneRoot R) S f w (l*2^n) →
      Remote.Located (oneRoot R) w (l*2^n) →
      (∀ x ∈ box (l*2^n), w+x ∈ box N) →
      let P := oneRoot R ∘ place N w
      ∀ z ∈ box (2*2^n), ∀ q, 0 ≤ q → q ≤ 1 →
      Linear.Clear (q ∘ oneRoot R) (w+z) (L*t) →
      Jump.full G q P β (2^n) →
      Mirrored (XY.freeState β) G q P z t ρ K C := by
  obtain ⟨D,_,h₁⟩ := Diagonal.three ht
  obtain ⟨C,hC,h₂⟩ := Weak.Word.uniform ht
  obtain ⟨L₀,hL₀,h₃⟩ := inner
  refine ⟨max 20 (D+3),le_max_left .., L₀,hL₀,C,hC,?_⟩
  intro ρ hρ hh
  obtain ⟨K,hK,hfour⟩ := h₁ hρ hh
  refine ⟨K,hK,?_⟩
  intro β n hp t ht N l L hl hL hs R hR S G w f hf ho hm P z hz q hn hu hc hfull
  have h12 := hL₀.trans hL
  have h6 := (Nat.mul_le_mul_right t (show 6 ≤ L by omega)).trans hs
  have hsub := tile_subset h6 hz
  have hsmall : t ≤ 2^n := by omega
  have he := hfour β n hp N l ((le_max_right ..).trans hl) R hR S w f hf hm q hn hu hfull
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (Remote.tile_point h12 hc (close hx)).2.2
  · intro x hx y hy
    exact lower_identified _ h12 (h₃ L hL β t ht) hc hx hy
  · intro x hx y hy
    rw [response_comm]
    exact hfull y (hsub hy) x (hsub hx)
  · intro j r hj hr x hx a ha e he' hxa hxe
    exact he j r hj (hr.trans hsmall) x (hsub hx) a (hsub ha) e (hsub he') hxa hxe
  · exact (h₂ β N l (2^n) ((le_max_left ..).trans hl) R hR w ho hm q hu).mono hsub
      (Nat.mul_le_mul_left _ hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
end
