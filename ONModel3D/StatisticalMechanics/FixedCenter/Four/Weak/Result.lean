module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Mean

/-! The pointwise coefficient identity for the weak-coordinate rotation.
This supplies the first-variation identity of Four.Divergence.variance_le. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory Moderate Elliptic

variable {N : ℕ+} {T I : Type} [Fintype T] [DecidableEq T] {a b c d : Fin N}

theorem identity_of_variation [Fintype I] (S : Finset T) (ν : Measure (I → Spin N))
    [IsFiniteMeasure ν] (ℓ : T → I) (b c d : Fin N) (w : T → ℝ) (i : S) (ξ : S → ℝ)
    (h : ∫ σ, variation S ℓ b c d w i ξ σ ∂ν = 0) :
    ξ i * A S ν ℓ b c w i ξ =
      -(∑ j, D j (Hstar S ν ℓ b c d w i j) ξ) - D i (A S ν ℓ b c w i) ξ := by
  let F := amplitude S ℓ b c w i ξ
  let Y (σ : I → Spin N) := axis ℓ c σ i
  let U (j : S) (σ : I → Spin N) :=
    (ξ j - axis ℓ c σ j) * (F σ * axis ℓ d σ i * axis ℓ d σ j)
  have hc : Continuous F := (probe_amplitude S ℓ b c w i).cont ξ
  have hi : Integrable F ν := Record.integrable_continuous hc
  have hy : Integrable (fun σ => Y σ * F σ) ν :=
    Record.integrable_continuous ((continuous_axis_apply ℓ c i).mul hc)
  have hu (j : S) : Integrable (U j) ν :=
    Record.integrable_continuous ((continuous_const.sub (continuous_axis_apply ℓ c j)).mul
      ((probe_pair S ℓ b c d w i j).cont ξ))
  change ∫ σ, (∑ j, U j σ) - Y σ * F σ ∂ν = 0 at h
  rw [integral_sub (integrable_finsetSum _ fun j _ => hu j) hy,
    integral_finsetSum _ fun j _ => hu j] at h
  have h₁ (j : S) : D j (Hstar S ν ℓ b c d w i j) ξ = -(∫ σ, U j σ ∂ν) :=
    D_Hstar S ν ℓ b c d w i j j ξ
  have h₂ : D i (A S ν ℓ b c w i) ξ =
      -(∫ σ, (ξ i - Y σ) * F σ ∂ν) := D_A S ν ℓ b c w i i ξ
  simp only [h₁, h₂, Finset.sum_neg_distrib, neg_neg, sub_mul]
  rw [integral_sub (hi.const_mul _) hy, integral_const_mul]
  change ξ i * (∫ σ, F σ ∂ν) = _
  linarith

theorem identity [AddCommGroup T] (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (β : ℝ) (p : Site →+ T) (s h : ℝ) (S : Finset T) (w : T → ℝ) (i : S) (ξ : S → ℝ) :
    let ν := Record.law (pendantAction β p a b s h)
    let F := A S ν Sum.inr b c w
    let G := Hstar S ν Sum.inr b c d w
    ξ i * F i ξ = -(∑ j, D j (G i j) ξ) - D i (F i) ξ := by
  have hH := Anisotropy.continuous_pendantAction β p a b s h
  have := Record.law_probability hH
  exact identity_of_variation S _ _ b c d w i ξ
    (integral_variation hH (changes_pendant hac had hbc hbd β p s h) hbc hbd hcd S Sum.inr w i ξ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
