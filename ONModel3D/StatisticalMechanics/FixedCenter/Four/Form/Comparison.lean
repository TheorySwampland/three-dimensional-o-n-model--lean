module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Normalize

/-! Conversion of the mass inequality for an oblique test to the pointwise
bound for the divergence operator. Only positivity of the observation density
is required in this normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

open MeasureTheory Moderate Elliptic
open scoped ContDiff

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β : ℝ} {a b : Fin N}

theorem normalized {ρ z r : ℝ} (hp : 0 < ρ) (h : ρ * z ≤ r ^ 2) :
    z ≤ ρ * (r / ρ) ^ 2 := by
  apply le_of_mul_le_mul_left _ hp
  exact h.trans_eq (by field_simp)

theorem of_test (hβ : 0 ≤ β) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
    (S : Finset T) (w : T → ℝ) (ψ : (S → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ξ : S → ℝ)
    (ht :
      let f := Pivot.f β p a b s h c S ξ
      let v (k : S) := D k ψ ξ
      let d (k : S) := D k (D k ψ) ξ
      let α (k : S) (y : Vertex T → SpinSpace N) := (ξ k - y (.inr k) c) * v k - d k
      Wick.mass (Pivot.J β p) (Pivot.u a h) f 1 *
        (∑ i : S, ∑ j : S, Bridge.M (Pivot.J β p) (Pivot.u a h)
          (fun y => f y * (α i y * α j y - if i = j then v i ^ 2 else 0)) b
          (Pivot.lift w) (.inr i) (.inr j)) ≤
        (Wick.first (Pivot.J β p) (Pivot.u a h) b (Pivot.lift w)
          (fun y => f y * Oblique.D Sum.inr b c S ξ d v y)) ^ 2) :
    let ν := Record.law (pendantAction β p a b s h)
    let ρ := Noise.density S ν (Weak.axis Sum.inr c)
    let A := Weak.A S ν Sum.inr b c w
    ∑ i, ∑ j, Divergence.term (q β p a b s h c S w i j) i j ψ ξ ≤
      ρ ξ * L ρ A ψ ξ ^ 2 := by
  dsimp only at ht ⊢
  rw [mass_density β p hab s h c S ξ,
    first_divergence β p hab s h c S w hψ ξ] at ht
  unfold L
  apply normalized (density_pos β p s h c S a b ξ)
  simp only [term_q hβ p a b s h c S w ψ ξ]
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end
