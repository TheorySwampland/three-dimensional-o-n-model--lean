module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Application
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Expense
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Direction
import Mathlib.Tactic.Linarith

/-! Fixed-time change of variables for the forward replica displacement,
with the one-copy entropy and the expected tangent errors made explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set Replica Linear
open Split (Box base base_weight)

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [Fintype E] [DecidableEq ι] [DecidableEq κ]
  {u v : E → ι} {J t : E → ℝ} {D b ℓ σ s q C : ℝ} {d : ι → ℝ}
  {g : (ι → ℝ) → ι → ℝ} {L : Matrix (Option κ) (Option κ) ℝ}

variable {ρ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ]
  {γ : κ → Bool} {B : (ι → ℝ) → Finset ι} {G K P r k W X Z M Y : ℝ}

/-- `M` bounds the log moment of the price, `Y` the one-copy entropy,
`k` the expected number of exceptional sites, `W` the expected price at
twice the twist, `X` the displacement square and `Z` the Jacobian square. -/
theorem bound (h : Network u v J D) (hb : 0 < b) (hd : Box d)
    (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s)) (hLip : ∃ K, LipschitzWith K g)
    (hσ : 0 < σ) (hK : 0 ≤ K) (hr' : 0 ≤ r) (hP : 0 ≤ P)
    (hG : ∀ x i, |g x i| ≤ G) (hGP : Real.sqrt (Fintype.card (Option κ) : ℝ) * G ≤ P)
    (hρ : ρ ≪ volume) (hbox : ∀ᵐ x ∂ρ, x ∈ Icc 0 d)
    (hi : Integrable (fun x =>
      Real.log (Transport.volumeDensity ρ x / Split.density d (base u v J d) x)) ρ)
    (hY : (∫ x, Real.log (Transport.volumeDensity ρ x / Split.density d (base u v J d) x) ∂ρ) ≤ Y)
    (hB : Measurable B) (hk : (∫ x, ((B x).card : ℝ) ∂ρ) ≤ k)
    (hM : Real.log (∫ x, Real.exp (Amplify.price u v J t d r x)
      ∂Split.law d (base u v J d)) ≤ M)
    (hW : (∫ x, Amplify.price u v J (fun e => 2 * t e) d r x ∂ρ) ≤ W)
    (hX : (∫ ω, Tangent.square (displacement L s g (Coordinate.encode b (fun p => d p.2) ω.1))
      ∂law ρ γ σ) ≤ X)
    (hZ : (∫ ω, Tangent.jacobianError g (Coordinate.encode b (fun p => d p.2) ω.1)
      ∂law ρ γ σ) ≤ Z) :
    (∫ ω, ∑ i, Amplify.G u v J t b d (B (replica ω.1 none)) (replica ω.1 none) i *
      displacement L s g (Coordinate.encode b (fun p => d p.2) ω.1) (none, i) ∂law ρ γ σ) ≤
    M + (1 + ℓ⁻¹) * ((Fintype.card (Option κ) : ℝ) * Y) +
      Tangent.estimate D b K σ P r (Fintype.card ι) k W X Z
        (2 * Real.exp (1 / 2) * Fintype.card (Option κ) * Fintype.card ι) := by
  have hq : 1 ≤ q := by linarith only [hg.nonneg, hC]
  have hℓ' : ℓ ≤ 1 := hr.trans (by nlinarith only [sq_nonneg s, hs.2])
  let F (w : ι → ℝ) := Amplify.G u v J t b d (B w) w
  let f (ω : Sample κ ι) := ∑ i, F (replica ω.1 none) i *
    displacement L s g (Coordinate.encode b (fun p => d p.2) ω.1) (none, i)
  have hF (i : ι) : Integrable (fun x => F x i) ρ := integrable_G h t b hbox hB i
  have hgm : Measurable g := hLip.choose_spec.continuous.measurable
  have hf : Integrable f (law ρ γ σ) := integrable_displacement_pair γ hσ hF L s hgm hG b d
  obtain ⟨he, he'⟩ :=
    expense_bound h hL hq hLip hG hσ hK hr' hP hbox hB hk hW hX hZ
  refine le_trans ?_ (add_le_add le_rfl he')
  rw [← sub_le_iff_le_add, ← integral_sub hf he]
  refine price_transfer h hb hd hL hg hC hs hℓ hr hLip hσ hρ hbox hi hY hM
    (hf.sub he) ?_
  intro ω hw
  let z := Coordinate.encode b (fun p => d p.2) ω.1
  have hp (c : Option κ) (i : ι) : |displacement L s g z (c, i)| ≤ P :=
    (hL.abs_displacement_le hq hG s z c i).trans hGP
  exact ⟨B (replica ω.1 none), Tangent.estimate_le_lowerBound h hb hd t _ r
    (reading γ ω.2) hσ (le_scale γ hσ) hK hℓ' none hw hp g⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
