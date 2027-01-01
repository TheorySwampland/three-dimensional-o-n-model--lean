module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.PanelCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the decay and its base before choosing a positive radius exponent or a clipping threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Profile (Panel base)
variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {c B α : ℝ}

theorem limit (k : ℕ) (C₀ : ℝ) (hc : 0 < c) (hB : 1 ≤ B)
    (ha : 0 < α) (hd : 0 < δ) :
    ∃ d ≥ k, ∀ D ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ (T : Panel A) (g : T.Test → X → Direction) (x : X) (q : T.Test → ℝ)
      (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hp : T.Positive q),
      T.legs.card ≤ j → base ∘ g = q →
      Subword T.atoms (fun o => q (T.joint o)) T.legs (T.score q) B →
      (∀ i ∈ T.legs, (∑ o ∈ T.atoms, q (T.joint o) *
        (if C₀ < |T.score q o i| then 1 else 0)) ≤ exp (-c*j)) →
      let U := T.ordinary g q hg hq hp
      (∀ i ∈ U.legs.insertNone, ∑ o ∈ U.atoms, U.q o *
        Profile.gauge U d x o i ^ (Profile.degree d*(4*d)) ≤ D * exp (charge c/3*j)) →
      Close T g x q k (Arm.test α k j) C₀ δ (charge c) B j := by
  obtain ⟨d,hk,ht⟩ := rare (C₀ := C₀) k hc ha hd
  refine ⟨d,hk,fun D hD => ?_⟩
  filter_upwards [ht,panel_moment (A := A) (X := X) k d hc hD hk]
    with j h₁ h₂ T g x q hg hq hp hl he hs ho U hh
  have hm := h₂ T g x q hg hq hp hl hh
  have hi := h₁ (U.table x) hl hm (panel_overflow T g x q hg hq hp he ho)
  have hu : Arm.test α k j ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hb := simultaneous (U.table x) hB (panel_subword T g x q hg hq hp he hs)
    (charge_pos hc) (exp_pos _).le hu hi ((smaller _ (Nat.mul_le_mul_left 4 hk)).trans hm)
  unfold Close
  constructor
  · rw [← reduced_eq T g x q hg hq hp,← series_eq T g x q hg hq hp]
    exact hb.1
  have hq' := hb.2
  change ∀ i ∈ T.legs, ∑ o ∈ T.atoms, (base ∘ g) (T.joint o) *
    |coeff 0 (clip k (Arm.test α k j) C₀ δ (T.leg g o i x)) -
      coeff 0 (T.leg g o i x)| ≤ _ at hq'
  rw [he] at hq'
  exact hq'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
