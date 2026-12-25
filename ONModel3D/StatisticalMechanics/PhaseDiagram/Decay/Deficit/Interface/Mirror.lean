module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Fine

/-! The moments of the corrected overlap of a table with its mirror image, module 七 of
research/phase-diagram/work/deficit.md, with the argument in deficit-mirror.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+}

/-- The mirror image of a site. -/
def reflect (p : ℤ) (x : Site) : Site := ![2*p - x 0, x 1, x 2]

/-- The mirror image of a configuration. -/
def flip (p : ℤ) (σ : SpinConfiguration N) : SpinConfiguration N := fun x => σ (reflect p x)

/-- A site moved along the normal. -/
def slide (u : ℤ) (x : Site) : Site := ![x 0 + u, x 1, x 2]

/-- The layers in front of the mirror `p`: the layer `l` consists of full cells of the side
`d l` at depths between `w l` and `2 * w l`, and carries a projection onto low polynomials. The
depths of two layers differ by a factor two, and the cells are smaller than the depth by a power. -/
structure Layers (p : ℤ) (g W R k : ℕ) (ε b : ℝ) {B : ℕ} (o : Fin B → Site) (S : Fin B → Finset Site)
    (w d : Fin B → ℕ) (E₀ : Fin B → Site → Site → ℝ) : Prop where
  depth : ∀ l, g ≤ w l ∧ w l ≤ W
  apart : ∀ l l', l ≠ l' → 2 * w l ≤ w l' ∨ 2 * w l' ≤ w l
  range : ∀ l, S l ⊆ front₀ p (w l) (2 * w l) R
  full : ∀ l, ∀ x ∈ S l, cell (o l) (d l) x ⊆ S l
  side_le : ∀ l, d l ≤ w l
  side_small : ∀ l, (d l : ℝ) ≤ max 1 (b * ((w l : ℝ) * (R / w l : ℝ) ^ (-ε)))
  side_ge : ∀ l, (w l : ℝ) * (R / w l : ℝ) ^ (-ε) ≤ b * d l
  low : ∀ l, Low (o l) (d l) k b (E₀ l) ∨ (d l = 1 ∧ E₀ l = fun x y => if x = y then 1 else 0)

/-- Symmetric weights on multiples of eight times the depth, one at zero, which annihilate the
polynomials of degree below `K`. -/
structure Shift (K : ℕ) (b : ℝ) (a : ℤ → ℝ) : Prop where
  zero : a 0 = 1
  symmetric : ∀ m, a (-m) = a m
  range : ∀ m : ℤ, (K:ℤ) < |m| → a m = 0
  bound : ∑ m ∈ Finset.Icc (-(K:ℤ)) K, |a m| ≤ b
  kill : ∀ e : ℕ, e < K → ∑ m ∈ Finset.Icc (-(K:ℤ)) K, a m * (m:ℝ) ^ e = 0

/-- The overlap of the coarse coordinates of all layers with their mirror image, corrected by
common shifts along the normal. -/
def overlap (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R K : ℕ) (p : ℤ) {B : ℕ}
    (S : Fin B → Finset Site) (w : Fin B → ℕ) (E₀ : Fin B → Site → Site → ℝ) (a : ℤ → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ l, ∑ x ∈ S l, ∑ y ∈ S l, E₀ l x y * ∑ m ∈ Finset.Icc (-(K:ℤ)) K, a m *
    (signalAt i j ν R (slide (8 * w l * m) x) σ *
      signalAt i j ν R (slide (8 * w l * m) (reflect p y)) σ)

/-- The mirror moments. Every ordinary slot carries a high row kernel in one layer, the slots in
`T` are exceptional. The exponents `κ`, `C` and the ratio exponent `s` are absolute. -/
def MirrorMoment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ κ > (0:ℝ), ∃ s > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ K : ℕ, ∃ η₁ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ k : ℕ, ∀ b : ℝ,
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C₁ ≥ (1:ℝ), ∃ N₀ : ℕ, Late i j ν η C₀ fun R =>
      ∀ g W : ℕ, 1 ≤ g → 1 ≤ W → N₀ * W ≤ R → (W:ℝ) * (R/W:ℝ)^(-s) ≤ g →
        ∀ (p : ℤ) (B : ℕ) (o : Fin B → Site) (S : Fin B → Finset Site) (w d : Fin B → ℕ)
          (E₀ : Fin B → Site → Site → ℝ) (a : ℤ → ℝ), Layers p g W R k ε b o S w d E₀ → Shift K b a →
          ∀ (f n : ℕ), ((f + n : ℕ) : ℝ) ≤ (R/W:ℝ)^κ → ∀ (T : Finset (Fin f)) (l : Fin f → Fin B)
            (c : Fin f → ℕ) (u : Fin f → Site) (S' : Fin f → Finset Site) (H : Fin f → Site → Site → ℝ),
            (∀ e ∉ T, High (u e) (c e) k b (H e) ∧ c e ≤ d (l e) ∧ S' e ⊆ S (l e) ∧
              ∀ x ∈ S' e, cell (u e) (c e) x ⊆ S' e) →
            (∀ e ∈ T, Local (u e) (c e) b (H e) ∧ (c e : ℝ) ≤ b * W ∧ S' e ⊆ front₀ p g R R ∧
              ∀ x ∈ S' e, cell (u e) (c e) x ⊆ S' e) →
              |∫ σ, (∑ y ∈ Fintype.piFinset S', rows u c H (fun x => appellAt i j ν R x σ) y *
                  rows u c H (fun x => appellAt i j ν R x (flip p σ)) y) *
                    overlap i j ν R K p S w E₀ a σ ^ n ∂ν.toMeasure| ≤
                C₁ ^ (f+n) * ((f+n : ℕ) : ℝ) ^ (((f+n : ℕ) : ℝ)/2) *
                  (R/W:ℝ) ^ (C * ((ε+η) * (f+n) + T.card))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
