module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Slice

/-! The conditional mean `look` at a set of pendants is the posterior mean for the record of
these pendants under the law of the lattice spins. See
research/critical-state/work/moderate.md, section 三. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Domination (pendantFactor pendantWeight continuous_pendantFactor pendantWeight_pos exp_pendantAction)
open Site (siteLaw sliceLaw siteLaw_of_notMem)
variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β s h : ℝ} {k : ℕ}
  {G : (DyadicTorus k → Spin N) → ℝ}

theorem inr_mem_chosen {T : Type} [Fintype T] {ω : T → Bool} {t : T} :
    (Sum.inr t : Vertex T) ∈ chosen ω ↔ ω t = true := by
  simp [chosen]

theorem inl_notMem_chosen {T : Type} [Fintype T] {ω : T → Bool} {t : T} :
    (Sum.inl t : Vertex T) ∉ chosen ω := by
  simp [chosen]

/-- The outcomes read from the pendants. -/
def outcome {T : Type} (a b : Fin N) (ω : T → Bool) (z : T → Disc a b) (t : T) : Outcome a b :=
  ((ω t, z t), true)

/-- The integral over one pendant. -/
theorem integral_site (ω : DyadicTorus k → Bool) (τ : Vertex (DyadicTorus k) → Spin N)
    (t : DyadicTorus k) (η : DyadicTorus k → Spin N) :
    ∫ ζ, pendantFactor a b s h (η t) ζ ∂siteLaw hab (chosen ω) τ (.inr t) =
      pendantWeight a b s h (η t) *
        reading hab s h t (outcome a b ω (fun t => spinProj a b (τ (.inr t))) t) η := by
  have hw := (pendantWeight_pos a b s h (η t)).ne'
  cases hω : ω t
  · have h1 : (Sum.inr t : Vertex (DyadicTorus k)) ∉ chosen ω := by
      rw [inr_mem_chosen, hω]
      exact Bool.false_ne_true
    rw [siteLaw_of_notMem hab _ _ h1, outcome, hω, reading_false, mul_one]
    rfl
  · have h1 : (Sum.inr t : Vertex (DyadicTorus k)) ∈ chosen ω := inr_mem_chosen.mpr hω
    have hc : Continuous fun ζ : Spin N => pendantFactor a b s h (η t) ζ :=
      (continuous_pendantFactor a b s h).comp (Continuous.prodMk_right (η t))
    rw [siteLaw, ite_eq_left h1, integral_map
      (Site.continuous_join hab _).measurable.aemeasurable hc.aestronglyMeasurable, outcome, hω,
      reading_true]
    change slab hab s h (spinProj a b (τ (.inr t))) (η t) = _
    simp only [quotient]
    exact (mul_div_cancel₀ _ hw).symm

/-- Integration over the lattice spins and the pendants with fixed projections. -/
theorem integral_slice (hG : Continuous G) (ω : DyadicTorus k → Bool)
    (τ : Vertex (DyadicTorus k) → Spin N) :
    ∫ σ, G (lower σ) * Real.exp (dyadicAction β a b k s h σ) ∂sliceLaw hab (chosen ω) τ =
      ∫ η, G η * joint (reading hab s h) Finset.univ
          (outcome a b ω fun t => spinProj a b (τ (.inr t))) η *
        (Real.exp (Large.action β (dyadicProjection k) η) * ∏ t, pendantWeight a b s h (η t))
          ∂prior (DyadicTorus k) N := by
  let m : Vertex (DyadicTorus k) → Measure (Spin N) := siteLaw hab (chosen ω) τ
  have hm (i : Vertex (DyadicTorus k)) : IsProbabilityMeasure (m i) := by
    unfold m
    infer_instance
  have hl : (fun t : DyadicTorus k => m (.inl t)) = fun _ => sphereLaw N :=
    funext fun t => siteLaw_of_notMem hab _ _ inl_notMem_chosen
  have hp := measurePreserving_sumPiEquivProdPi_symm m
  have hH := continuous_dyadicAction β a b k s h
  have hc : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      G (lower σ) * Real.exp (dyadicAction β a b k s h σ) :=
    (hG.comp continuous_lower).mul hH.rexp
  have he (z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N)) :
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Vertex (DyadicTorus k) => Spin N).symm z =
        Sum.elim z.1 z.2 := by
    funext x
    rcases x with x | x <;> rfl
  have h1 := hp.integral_comp' fun σ => G (lower σ) * Real.exp (dyadicAction β a b k s h σ)
  simp only [he] at h1
  change _ = ∫ σ, G (lower σ) * Real.exp (dyadicAction β a b k s h σ) ∂sliceLaw hab (chosen ω) τ at h1
  have hs : Continuous fun z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N) =>
      (Sum.elim z.1 z.2 : Vertex (DyadicTorus k) → Spin N) := by
    refine continuous_pi fun x => ?_
    rcases x with x | x
    exacts [(continuous_apply x).comp continuous_fst, (continuous_apply x).comp continuous_snd]
  have hi := integral_prod (μ := Measure.pi fun t : DyadicTorus k => m (.inl t))
    (ν := Measure.pi fun t : DyadicTorus k => m (.inr t))
    (fun z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N) =>
      G (lower (Sum.elim z.1 z.2)) * Real.exp (dyadicAction β a b k s h (Sum.elim z.1 z.2)))
        (integrable_continuous (hc.comp hs))
  rw [← h1, hi, hl]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have h2 (ζ : DyadicTorus k → Spin N) : G (lower (Sum.elim η ζ)) *
      Real.exp (dyadicAction β a b k s h (Sum.elim η ζ)) =
        G η * Real.exp (Large.action β (dyadicProjection k) η) *
          ∏ t, pendantFactor a b s h (η t) (ζ t) := by
    rw [exp_pendantAction, ← mul_assoc]
    rfl
  simp only [h2]
  rw [integral_const_mul]
  have h3 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun t : DyadicTorus k => m (.inr t))
    fun t ζ => pendantFactor a b s h (η t) ζ
  rw [h3]
  simp only [m, integral_site, Finset.prod_mul_distrib, joint]
  ring

theorem integral_slice_eq (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hG : Continuous G) (ω : DyadicTorus k → Bool) (τ : Vertex (DyadicTorus k) → Spin N) :
    ∫ σ, G (lower σ) * Real.exp (dyadicAction β a b k s h σ) ∂sliceLaw hab (chosen ω) τ =
      partition (dyadicAction β a b k s h) * moment (lattice β a b k s h) (reading hab s h)
        Finset.univ G (outcome a b ω fun t => spinProj a b (τ (.inr t))) := by
  have := outcome_probability (a := a) (b := b) (p := 0) le_rfl zero_le_one
  have hf := kernel_reading (T := DyadicTorus k) (p := 0) hab hs hs1 hh hh1 le_rfl zero_le_one
  set x := outcome a b ω fun t => spinProj a b (τ (.inr t)) with hx
  have hx' : Continuous fun η : DyadicTorus k → Spin N => (x, η) := Continuous.prodMk_right x
  have hj : Continuous fun η => joint (reading hab s h) Finset.univ x η :=
    (hf.joint_continuous Finset.univ).comp hx'
  have hZ := LeeYang.partition_pos (continuous_dyadicAction β a b k s h)
  have h1 := integral_slice hab (β := β) (s := s) (h := h) hG ω τ
  have h2 := Domination.integral_lattice β a b k s h (hG.mul hj)
  have h3 := integral_lattice (β := β) (a := a) (b := b) (s := s) (h := h) (hG.mul hj)
  refine h1.trans (h2.symm.trans ?_)
  have h4 : moment (lattice β a b k s h) (reading hab s h) Finset.univ G x =
      mean (dyadicAction β a b k s h) fun σ => (G * fun η => joint (reading hab s h) Finset.univ x η)
        (lower σ) := h3
  rw [h4, mean, mul_div_cancel₀ _ hZ.ne']
  rfl

/-- The density of the read projections. -/
theorem weight_eq_evidence (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ω : DyadicTorus k → Bool) (τ : Vertex (DyadicTorus k) → Spin N) :
    weight hab (dyadicAction β a b k s h) (chosen ω) τ = partition (dyadicAction β a b k s h) *
      evidence (lattice β a b k s h) (reading hab s h) Finset.univ
        (outcome a b ω fun t => spinProj a b (τ (.inr t))) := by
  have h1 := integral_slice_eq hab (β := β) hs hs1 hh hh1 (continuous_const (y := (1 : ℝ))) ω τ
  simp only [one_mul] at h1
  refine Eq.trans ?_ h1
  have hp := Site.graft_preserving hab (chosen ω) τ
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (continuous_dyadicAction β a b k s h).rexp.aestronglyMeasurable).symm

/-- The conditional mean is the posterior mean. -/
theorem look_eq_post (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hG : Continuous G) (ω : DyadicTorus k → Bool) (τ : Vertex (DyadicTorus k) → Spin N) :
    look hab (dyadicAction β a b k s h) (fun σ => G (lower σ)) (chosen ω) τ =
      post (lattice β a b k s h) (reading hab s h) Finset.univ G
        (outcome a b ω fun t => spinProj a b (τ (.inr t))) := by
  have hH := continuous_dyadicAction β a b k s h
  have hZ := LeeYang.partition_pos hH
  have h1 := integral_slice_eq hab (β := β) hs hs1 hh hh1 (continuous_const (y := (1 : ℝ))) ω τ
  simp only [one_mul] at h1
  have hGl : Continuous fun σ : Vertex (DyadicTorus k) → Spin N => G (lower σ) :=
    hG.comp continuous_lower
  rw [Site.look_eq hab _ τ hH hGl, h1]
  have h2 := integral_slice_eq hab (β := β) hs hs1 hh hh1 hG ω τ
  refine (congrArg (· / _) h2).trans ?_
  rw [mul_div_mul_left _ _ hZ.ne', post, evidence]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
