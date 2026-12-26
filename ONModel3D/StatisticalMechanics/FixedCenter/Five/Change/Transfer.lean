module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Law

/-! Variational transfer for the sampled replica stack. Auxiliary marks may
depend on the full sample, since the same test and full-measure set work
simultaneously for every choice of exceptional sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set Replica Linear
open Split (Box base base_weight)

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [Fintype E] [DecidableEq ι] [DecidableEq κ]
  {u v : E → ι} {J t : E → ℝ} {D b ℓ σ s q C : ℝ} {d : ι → ℝ}
  {g : (ι → ℝ) → ι → ℝ} {L : Matrix (Option κ) (Option κ) ℝ}

variable {γ : κ → Bool} {U : (ι → ℝ) → ℝ} {M : ℝ}
  {P : Measure (Sample κ ι)} [IsProbabilityMeasure P]

theorem transfer_map {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → Sample κ ι} {V : Ω → ℝ}
    (h : Network u v J D) (hb : 0 < b) (hd : Box d)
    (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s)) (hLip : ∃ K, LipschitzWith K g)
    (hσ : 0 < σ) (hU : Measurable U) (hM : Moment (Split.law d (base u v J d)) U M)
    (hP : P ≪ law (Split.law d (base u v J d)) γ σ)
    (hi : Integrable (llr P (law (Split.law d (base u v J d)) γ σ)) P)
    (hX : MeasurePreserving X ν P) (hV : Integrable V ν)
    (hle : ∀ᵐ x ∂ν, ∃ (B : Finset ι) (r : ℝ),
      (∀ w ∈ Icc 0 d, Amplify.A u v J t d B w - r ≤ U w) ∧
      V x ≤ lower u v J t D b d γ σ L s ℓ g B r (X x)) :
    (∫ x, V x ∂ν) ≤ M +
      (1 + ℓ⁻¹) * ∫ ω, llr P (law (Split.law d (base u v J d)) γ σ) ω ∂P := by
  have := (base_weight u v J d).prob hd
  have := probability_law (Split.law d (base u v J d)) γ hσ
  have hf := Tangent.motion_experiment hL hg hC hs (step_forward s) hLip
  have hb' := Tangent.motion_experiment hL hg hC hs (step_reverse hℓ.le hr) hLip
  have hF := hf.moment u v J hb hd γ hσ hU hM
  have hG := hb'.moment u v J hb hd γ hσ measurable_const (Moment.zero _)
  refine (Relative.of_ac hP hi).cancel_map hX.measurable hX.map_eq hF hG hℓ hV ?_
  have h1 := ae_lower_le h hb hd hL hg hC hs hℓ hr hLip t γ σ U
  filter_upwards [hX.quasiMeasurePreserving.ae (hP.ae_le h1), hle] with x hx hx'
  obtain ⟨B, r, hB, hr'⟩ := hx'
  exact hr'.trans (hx B r hB)

theorem transfer {V : Sample κ ι → ℝ}
    (h : Network u v J D) (hb : 0 < b) (hd : Box d)
    (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s)) (hLip : ∃ K, LipschitzWith K g)
    (hσ : 0 < σ) (hU : Measurable U) (hM : Moment (Split.law d (base u v J d)) U M)
    (hP : P ≪ law (Split.law d (base u v J d)) γ σ)
    (hi : Integrable (llr P (law (Split.law d (base u v J d)) γ σ)) P)
    (hV : Integrable V P)
    (hle : ∀ᵐ ω ∂P, ∃ (B : Finset ι) (r : ℝ),
      (∀ w ∈ Icc 0 d, Amplify.A u v J t d B w - r ≤ U w) ∧
      V ω ≤ lower u v J t D b d γ σ L s ℓ g B r ω) :
    (∫ ω, V ω ∂P) ≤ M +
      (1 + ℓ⁻¹) * ∫ ω, llr P (law (Split.law d (base u v J d)) γ σ) ω ∂P :=
  transfer_map h hb hd hL hg hC hs hℓ hr hLip hσ hU hM hP hi
    (MeasurePreserving.id P) hV hle

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
