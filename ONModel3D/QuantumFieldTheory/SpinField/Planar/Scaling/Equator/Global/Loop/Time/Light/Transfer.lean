module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lower
import Mathlib.Tactic.Linarith

/-! # One common placement for a difference of mutual informations

Only the negative reading uses localization. The positive reading is
tested from below at each internal matrix factor separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory Set
open UniqueCFT.Entropy
open Kosaki Mutual PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y : VonNeumannAlgebra H}

variable {l : Filter ℕ} {A C B : Patch} {K : ℝ}

/-- The positive tests and the separate comparison at the smaller
partner. The latter may use arbitrarily small enlargements. -/
structure Trials (l : Filter ℕ) (Ω : H) (X P Q : VonNeumannAlgebra H)
    (A C B : Patch) : Prop where
  fitted : Fitted l A C B
  strong : Strong (mesh l) (A.joint B) Ω X Q
  finite : FiniteInfo Ω X P
  upper : ∀ y : ℝ, mutualInfo Ω X P < y → ∀ᶠ u in mesh l, A.cost C u < y

theorem Trials.matrix [l.NeBot] (h : Trials l Ω X P Q A C B)
    (hΩ : ‖Ω‖ = 1) (hqx : Apart Q X)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ n in atTop,
      reading (Plane.record n ∅) (A i n) (C i n) (B i n) ≤ K+ε)
    {T : VonNeumannAlgebra H} (ht : Factor T) (hi : T ≤ X) :
    mutualInfo Ω T Q - mutualInfo Ω X P ≤ K := by
  by_contra! hn
  let δ := (mutualInfo Ω T Q - mutualInfo Ω X P - K)/4
  have hδ : 0 < δ := by unfold δ; linarith only [hn]
  have h₁ : ∀ᶠ u in mesh l, mutualInfo Ω T Q - δ < A.cost B u :=
    h.strong.factor (A.positive B) (A.normalized B) hΩ hqx.symm ht hi (sub_lt_self _ hδ)
  have h₂ := h.upper _ (lt_add_of_pos_right _ hδ)
  obtain ⟨u,hp,hn',hd⟩ := (h₁.and (h₂.and (h.fitted.approx he δ hδ))).exists
  unfold δ at hp hn' hd
  linarith only [hp,hn',hd,hn]

theorem transfer [l.NeBot] (hΩ : ‖Ω‖ = 1) (hp : Approximable P) (hx : Approximable X)
    (hy : Approximable Y) (hpy : Apart P Y) (hqx : Apart (join P Y) X)
    (ht : Trials l Ω X P (join P Y) A C B)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ n in atTop,
      reading (Plane.record n ∅) (A i n) (C i n) (B i n) ≤ K+ε) :
    chargeAt Ω P (join P Y) X ≤ ENNReal.ofReal K := by
  apply ht.finite.charge_le_of_matrix hΩ hp hx hy hpy hqx
  exact fun _ hF hsub => ENNReal.ofReal_mono (ht.matrix hΩ hqx he hF hsub)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
