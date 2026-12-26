module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Selection
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Price
import Mathlib.Tactic.Positivity

/-! The maximum over all marks pays a single log moment. The entropy
loss of the actual replica law is bounded by the one-copy entropy times
the number of tables. -/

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

theorem price_transfer {V : Sample κ ι → ℝ}
    (h : Network u v J D) (hb : 0 < b) (hd : Box d)
    (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s)) (hLip : ∃ K, LipschitzWith K g)
    (hσ : 0 < σ)
    (hρ : ρ ≪ volume) (hbox : ∀ᵐ x ∂ρ, x ∈ Icc 0 d)
    (hi : Integrable (fun x =>
      Real.log (Transport.volumeDensity ρ x / Split.density d (base u v J d) x)) ρ)
    (hY : (∫ x, Real.log (Transport.volumeDensity ρ x / Split.density d (base u v J d) x) ∂ρ) ≤ Y)
    (hM : Real.log (∫ x, Real.exp (Amplify.price u v J t d r x)
      ∂Split.law d (base u v J d)) ≤ M)
    (hV : Integrable V (law ρ γ σ))
    (hle : ∀ ω : Sample κ ι, (∀ c, replica ω.1 c ∈ Coordinate.box d) →
      ∃ S : Finset ι, V ω ≤ lower u v J t D b d γ σ L s ℓ g S (r * S.card) ω) :
    (∫ ω, V ω ∂law ρ γ σ) ≤ M + (1 + ℓ⁻¹) * ((Fintype.card (Option κ) : ℝ) * Y) := by
  have := (base_weight u v J d).prob hd
  have := probability_law ρ γ hσ
  have hm := (base_weight u v J d).hasDensity hd
  obtain ⟨hP, hI, hQ⟩ := Chain.entropy hm hρ hbox hi γ hσ
  have hU := Amplify.continuous_price h t d r
  have hF := (Moment.of_box hm hU.continuousOn).mono hM
  refine le_trans (transfer (t := t) h hb hd hL hg hC hs hℓ hr hLip hσ
    hU.measurable hF hP hI hV ?_) ?_
  · filter_upwards [hP.ae_le (ae_box hm γ σ)] with ω hw
    have hw' (c : Option κ) : replica ω.1 c ∈ Coordinate.box d :=
      Coordinate.mem_box.mpr fun i => Coordinate.mem_box.mp hw (c, i)
    obtain ⟨S, hS⟩ := hle ω hw'
    exact ⟨S, r * S.card, fun w _ => Amplify.le_price u v J t d r w S, hS⟩
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (hQ.trans
      (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _))) (by positivity)) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
