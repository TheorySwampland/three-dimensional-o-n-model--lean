module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward.Detector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The calibrated solution of the forward equation and its exact
one-step error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward

open Finset MeasureTheory Reference Meet.Green
open Meet.Reading (Hilbert positive)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o k T : ℕ} {q : ℕ → Letters A}
    {V : ∀ i, Hilbert (q (o+i)) →ₗ[ℝ] X} {S : ℤ → Pin.Source X E o →L[ℝ] E}
    {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)} {W : ∀ _ j : ℕ, Hilbert (q j)}
    {b : ℕ → ℕ → E} {d γ ω C B : ℝ}
variable {D R t ρ : ℝ}

theorem control {M : ℕ → ℕ → E →ₗ[ℝ] E} (h : Controls M S γ B t)
    (hv : decay (q := q) o T V k d ω C) (hω : γ < ω) (hC : 0 ≤ C)
    (hT : T ≤ o) (hz : Source.Drive q b W (2*o) o k d γ R)
    {x : X} (hx : ‖x‖ ≤ R) :
    let u := solve o T V S x b W
    let H := B*((1+expense C ω γ)*R)
    (∀ i, ‖u i‖ ≤ H*discount γ (i-o)) ∧
    ∀ i < 2*o, ‖Source.error M b u i‖ ≤ H*discount γ (-(o:ℤ))*t^i := by
  have hR := (norm_nonneg _).trans hx
  have h₁ := hv.direct hω hC hR hT hz
  have h₂ : R ≤ (1+expense C ω γ)*R :=
    le_mul_of_one_le_left hR (le_add_of_nonneg_right (expense_nonneg hC hω))
  refine h _ _ _ ?_ (fun i hi => (hz.low i hi).trans
    (mul_le_mul_of_nonneg_right h₂ (discount_pos _ _).le))
  rw [add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx h₁)

variable [Nonempty A] {r : ℕ} {K : Channel (width r) A}
    {hh : ∀ i, Homogeneous (q i)} {hq : ∀ i S x, 0 < entries (q i) S x}
    {hs : ∀ i < 2*o, K.push (q i) = q (i+1)} {Z : ∀ i, Hilbert (q i)}

/-- One-step evolution, prescribed readout, and the two weighted bounds. -/
structure Answer (hh : ∀ i, Homogeneous (q i)) (hq : ∀ i S x, 0 < entries (q i) S x)
    (hs : ∀ i < 2*o, K.push (q i) = q (i+1)) (T : ℕ)
    (V : ∀ i, Hilbert (q (o+i)) →ₗ[ℝ] X) (Z : ∀ i, Hilbert (q i)) (x : X)
    (k : ℕ) (d γ t A₀ B₀ : ℝ) (Y : ∀ i, Hilbert (q i)) : Prop where
  measured : read o T V Y = x
  initial : Y 0 = Z 0
  bound : ∀ j ≤ 2*o, Source.Bound (q j) k d (A₀*discount γ (j-o)) (Y j)
  step : ∀ j (hj : j < 2*o), Source.Bound (q (j+1)) k d (B₀*discount γ (-(o:ℤ))*t^j)
    (Y (j+1)-(advance (hh j) (hq j) (hs j hj) (Y j)+Z (j+1)))

variable {I : Type} [Fintype I]
    {Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q i)} {M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ}
    {L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j)} {b : ℕ → ℕ → I → ℝ}
    {S : ℤ → Pin.Source X (I → ℝ) o →L[ℝ] I → ℝ}

theorem answer (hk : 1 ≤ k) (hd : 0 < d) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (ht : ρ*exp γ < 1) (hD : 0 ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C) (hω : γ < ω)
    (hT : T ≤ o) (h : Controls M S γ B t) (hv : decay (q := q) o T V k d ω C)
    (hcal : Calibrated o T V L S)
    (hex : Couple.Expansion hh hq hs Λ M L Z b W)
    (hL : ∀ j ≤ 2*o, ∀ i < j, ∀ y, Source.Bound (q j) k d (D*ρ^(j-i)) (L i j (Pi.single y 1)))
    (hz : Source.Drive q b W (2*o) o k d γ R) {x : X} (hx : ‖x‖ ≤ R) :
    let H := B*((1+expense C ω γ)*R)
    Answer hh hq hs T V Z x k d γ t (Source.gain (Fintype.card I*D) ρ γ*H+R)
      (Fintype.card I*(D*ρ)*H) (Source.field L W (solve o T V S x b W)) := by
  intro H
  let u := solve o T V S x b W
  have hR := (norm_nonneg _).trans hx
  have he := expense_nonneg hC hω
  have hH : 0 ≤ H := by unfold H; positivity
  obtain ⟨hu,hr⟩ := control h hv hω hC hT hz hx
  refine ⟨hcal.exact _ _ _,Source.initial hex u,fun j hj => ?_,fun j hj => ?_⟩
  · have hw := Source.response_bound (u := u) hk hd hγ hρ ht hD hH (hL j hj) (fun i _ => hu i)
    rw [add_mul]
    exact hw.add (hz.high j hj) hk hd
  · rw [Source.equation hex u j hj,add_sub_cancel_left,← hex.first j hj]
    have h₁ := Source.column_bound hk hd (hL (j+1) hj j (Nat.lt_succ_self _)) (Source.error M b u j)
    rw [Nat.add_sub_cancel_left,pow_one] at h₁
    refine h₁.mono le_rfl le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr j hj)
      (mul_nonneg hD hρ)) (Nat.cast_nonneg _)).trans_eq ?_
    unfold H
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward
end
