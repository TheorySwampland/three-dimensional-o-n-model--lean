module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Link

/-! The mean over the coins and over the law with pendants is the mean over the outcomes of the
record. See research/critical-state/work/moderate.md, section 三. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β s h p : ℝ} {k : ℕ}
  {G : (DyadicTorus k → Spin N) → ℝ} {φ : ℝ → ℝ}

/-- The coins, the projections and the signs are independent. -/
theorem integral_outcomes {T : Type} [Fintype T] [DecidableEq T] (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {Ψ : (T → Outcome a b) → ℝ} (hc : Continuous Ψ)
    (hl : ∀ x, Ψ (outcome a b (fun t => (x t).1.1) fun t => (x t).1.2) = Ψ x) :
    ∫ x, Ψ x ∂(Measure.pi fun _ => outcomeLaw a b p) =
      ∑ ω, coin p ω * ∫ z, Ψ (outcome a b ω z) ∂discProduct a b T := by
  have := coin_probability hp hp1
  have := coin_probability (p := 1 / 2) (by norm_num) (by norm_num)
  have := outcome_probability (a := a) (b := b) hp hp1
  let D : (T → Bool) × (T → Disc a b) → ℝ := fun q => Ψ (outcome a b q.1 q.2)
  have h1 : MeasurePreserving (fun (x : T → Outcome a b) t => (x t).1)
      (Measure.pi fun _ => outcomeLaw a b p)
        (Measure.pi fun _ => (coinLaw p).prod (discLaw a b)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_fst
  have h2 := (measurePreserving_arrowProdEquivProdArrow Bool (Disc a b) T (fun _ => coinLaw p)
    fun _ => discLaw a b).comp h1
  have h3 : MeasurePreserving
      (fun x : T → Outcome a b => ((fun t => (x t).1.1), fun t => (x t).1.2))
      (Measure.pi fun _ => outcomeLaw a b p)
        ((Measure.pi fun _ => coinLaw p).prod (discProduct a b T)) := h2
  have hD : Continuous D := by
    refine hc.comp (continuous_pi fun t => ?_)
    exact (((continuous_apply t).comp continuous_fst).prodMk
      ((continuous_apply t).comp continuous_snd)).prodMk continuous_const
  have h4 := integral_map (μ := Measure.pi fun _ : T => outcomeLaw a b p)
    h3.measurable.aemeasurable (f := D) hD.aestronglyMeasurable
  rw [h3.map_eq] at h4
  have h5 : ∫ x, Ψ x ∂(Measure.pi fun _ => outcomeLaw a b p) =
      ∫ q, D q ∂(Measure.pi fun _ => coinLaw p).prod (discProduct a b T) := by
    refine Eq.trans ?_ h4.symm
    exact integral_congr_ae (ae_of_all _ fun x => (hl x).symm)
  rw [h5, integral_prod _ (integrable_continuous hD),
    integral_fintype (integrable_continuous (continuous_of_discreteTopology))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h6 : (Measure.pi fun _ : T => coinLaw p).real {ω} = coin p ω := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, coin]
    refine Finset.prod_congr rfl fun t _ => ?_
    cases ω t <;> simp [coinLaw, hp, hp1]
  rw [h6, smul_eq_mul]

include hab in
/-- The projections of the pendants are independent under the reference law. -/
theorem projections_preserving {T : Type} [Fintype T] :
    MeasurePreserving (fun (τ : Vertex T → Spin N) t => spinProj a b (τ (.inr t)))
      (prior (Vertex T) N) (discProduct a b T) := by
  have h1 := measurePreserving_sumPiEquivProdPi fun _ : Vertex T => sphereLaw N
  have h2 : MeasurePreserving (fun (η : T → Spin N) t => spinProj a b (η t)) (prior T N)
      (discProduct a b T) := measurePreserving_pi _ _ fun _ => spinProj_preserving hab
  exact h2.comp (measurePreserving_snd.comp h1)

/-- The mean of a reading of the prediction over the coins and the law with pendants. -/
theorem sum_coin_eq (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hG : Continuous G) (hφ : Continuous φ) :
    ∑ ω, coin p ω * mean (dyadicAction β a b k s h) (fun τ => φ (look hab (dyadicAction β a b k s h)
      (fun σ => G (lower σ)) (chosen ω) τ)) =
        ∫ x, evidence (lattice β a b k s h) (reading hab s h) Finset.univ x *
          φ (post (lattice β a b k s h) (reading hab s h) Finset.univ G x)
            ∂(Measure.pi fun _ : DyadicTorus k => outcomeLaw a b p) := by
  have := outcome_probability (a := a) (b := b) hp hp1
  have hf := kernel_reading (T := DyadicTorus k) hab hs hs1 hh hh1 hp hp1
  have hH := continuous_dyadicAction β a b k s h
  have hZ := LeeYang.partition_pos hH
  let Ψ : (DyadicTorus k → Outcome a b) → ℝ := fun x =>
    evidence (lattice β a b k s h) (reading hab s h) Finset.univ x *
      φ (post (lattice β a b k s h) (reading hab s h) Finset.univ G x)
  have hΨ : Continuous Ψ := hf.evidence_continuous.mul (hφ.comp (hf.post_continuous hG))
  have hl (x : DyadicTorus k → Outcome a b) :
      Ψ (outcome a b (fun t => (x t).1.1) fun t => (x t).1.2) = Ψ x := rfl
  refine Eq.trans ?_ (integral_outcomes hp hp1 hΨ hl).symm
  refine Finset.sum_congr rfl fun ω _ => congrArg (coin p ω * ·) ?_
  have hGl : Continuous fun σ : Vertex (DyadicTorus k) → Spin N => G (lower σ) :=
    hG.comp continuous_lower
  have hL := continuous_look (S := chosen ω) hab hH hGl
  have hF : Continuous fun τ => φ (look hab (dyadicAction β a b k s h)
      (fun σ => G (lower σ)) (chosen ω) τ) * Real.exp (dyadicAction β a b k s h τ) :=
    (hφ.comp hL).mul hH.rexp
  obtain ⟨M, hM⟩ := exists_bound hF
  have h1 := integral_graft hab (chosen ω) hF.measurable hM
  have hk := known_look (S := chosen ω) (H := dyadicAction β a b k s h)
    (F := fun σ => G (lower σ)) hab
  have h2 (τ : Vertex (DyadicTorus k) → Spin N) :
      ∫ q, φ (look hab (dyadicAction β a b k s h) (fun σ => G (lower σ)) (chosen ω)
        (graft hab (chosen ω) τ q.1 q.2)) *
          Real.exp (dyadicAction β a b k s h (graft hab (chosen ω) τ q.1 q.2))
            ∂fresh (Vertex (DyadicTorus k)) N = partition (dyadicAction β a b k s h) *
              Ψ (outcome a b ω fun t => spinProj a b (τ (.inr t))) := by
    simp only [hk.graft hab, integral_const_mul]
    change _ * weight hab (dyadicAction β a b k s h) (chosen ω) τ = _
    rw [weight_eq_evidence hab hs hs1 hh hh1, look_eq_post hab hs hs1 hh hh1 hG]
    simp only [Ψ]
    ring
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  have h3 := projections_preserving (T := DyadicTorus k) hab
  have hO : Continuous fun z : DyadicTorus k → Disc a b => Ψ (outcome a b ω z) :=
    hΨ.comp (continuous_pi fun t => (continuous_const.prodMk (continuous_apply t)).prodMk
      continuous_const)
  have h4 := integral_map (μ := prior (Vertex (DyadicTorus k)) N) h3.measurable.aemeasurable
    (f := fun z => Ψ (outcome a b ω z)) hO.aestronglyMeasurable
  rw [h3.map_eq] at h4
  rw [mean, h4]
  exact (congrArg (· / _) h1).trans (mul_div_cancel_left₀ _ hZ.ne')

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
