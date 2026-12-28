module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.CommonHit

/-! Sum the squared masses of two independent bridges over the
covering boxes. The same free volume must pass all the endpoint
tests. It is enough to detect meetings along arbitrarily large volumes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter
open NonGaussian (betaChi)

/-- Inputs of the two-endpoint argument in aperture/record. The single
bridge estimates are imposed on individual admissible endpoints.
Only the meeting test sees the sum over centers. -/
structure Meeting (D : ℝ) where
  B : ℕ
  L : ℕ
  a : ℝ
  A : ℝ
  K : ℝ
  radius : 0 < B
  inner : 0 < a
  pos : 0 < K
  detect : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∃ᶠ N in atTop, ∃ Z : Finset Site,
      (Z.card : ℝ) ≤ K * ((2 : ℝ)^j / 2^i)^3 ∧
      g β j ^ 2 ≤ K * ∑ z ∈ Z, meanHit (in_band hb).1.le a A N (B*2^i) j z ^ 2
  relay : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends a A j z,
      hit (in_band hb).1.le N (B*2^i) z e ^ 2 * g β i ≤
        K * hit (in_band hb).1.le N (11*(B*2^i)) z e * splitPair β (B*2^i) z e
  outer : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends a A j z,
      hit (in_band hb).1.le N (11*(B*2^i)) z e * g β i ≤ K * g β j ^ 2
  split : ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ z, ∀ e ∈ ends a A j z,
      splitPair β (B*2^i) z e * relative β i ≤ K * g β j ^ 2 * relative β j

namespace Meeting

variable {β D : ℝ} {i j : ℕ}

/-- Forget the split estimate, retaining the two bridge tests. -/
def common (h : Meeting D) : CommonHit D :=
  ⟨h.B,h.L,h.a,h.A,h.K,h.radius,h.inner,h.pos,h.detect,h.relay,h.outer⟩

/-- The scale factor is cubic since there is one covering box for the
common hit of the two bridges. The ratio of charges occurs only once. -/
theorem pair (h : Meeting D) (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hij : i + h.L ≤ j) (hw : (2 : ℝ)^j * m β ≤ D) :
    g β i ^ 2 * relative β i ≤
      h.K^5 * ((2 : ℝ)^j / 2^i)^3 * g β j ^ 2 * relative β j := by
  have he := h.common.pair hb hij hw (W := h.K * g β j ^ 2 * relative β j)
    (h.split β hb i j hij hw)
  exact he.trans_eq (by unfold common; dsimp; ring)

end Meeting
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
