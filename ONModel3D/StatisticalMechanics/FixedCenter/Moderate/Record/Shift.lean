module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Shift

/-! Translations of the torus preserve the law of the lattice spins and the record of all
pendants, so the readings of the predictions do not depend on the site. See
research/critical-state/work/moderate.md, section 三. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β s h p : ℝ} {k : ℕ}
  {G : (DyadicTorus k → Spin N) → ℝ} {φ : ℝ → ℝ}

/-- Translate a table on the torus. -/
def slide {X : Type} (z : DyadicTorus k) (ω : DyadicTorus k → X) (t : DyadicTorus k) : X :=
  ω (t + z)

theorem continuous_slide {X : Type} [TopologicalSpace X] (z : DyadicTorus k) :
    Continuous (slide (X := X) z) := continuous_pi fun t => continuous_apply (t + z)

theorem slide_preserving {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (z : DyadicTorus k) : MeasurePreserving (slide (X := X) z) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  let e : DyadicTorus k ≃ DyadicTorus k := Equiv.addRight z
  have hm := measurePreserving_piCongrLeft (fun _ : DyadicTorus k => μ) e.symm
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : DyadicTorus k => X) e.symm) = slide z := by
    funext ω v
    obtain ⟨w, rfl⟩ := e.symm.surjective v
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    exact congrArg ω (e.apply_symm_apply w).symm
  rwa [he] at hm

theorem integral_slide (hG : Continuous G) (z : DyadicTorus k) :
    ∫ ω, G (slide z ω) ∂lattice β a b k s h = ∫ ω, G ω ∂lattice β a b k s h := by
  rw [integral_lattice hG]
  refine (integral_lattice (hG.comp (continuous_slide z))).trans ?_
  exact Compare.mean_shift β (dyadicProjection k) s h a b z fun σ => G (lower σ)

theorem moment_slide (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hG : Continuous G)
    (z : DyadicTorus k) (x : DyadicTorus k → Outcome a b) :
    moment (lattice β a b k s h) (reading hab s h) Finset.univ (fun ω => G (slide z ω)) x =
      moment (lattice β a b k s h) (reading hab s h) Finset.univ G (slide z x) := by
  have := outcome_probability (a := a) (b := b) (p := 0) le_rfl zero_le_one
  have hf := kernel_reading (T := DyadicTorus k) (p := 0) hab hs hs1 hh hh1 le_rfl zero_le_one
  have hj (ω : DyadicTorus k → Spin N) : joint (reading hab s h) Finset.univ x ω =
      joint (reading hab s h) Finset.univ (slide z x) (slide z ω) :=
    (Fintype.prod_equiv (Equiv.addRight z)
      (fun t => reading hab s h t (slide z x t) (slide z ω)) (fun t => reading hab s h t (x t) ω)
        fun _ => rfl).symm
  have hx' : Continuous fun ω : DyadicTorus k → Spin N => (slide z x, ω) :=
    Continuous.prodMk_right _
  have hc := hG.mul ((hf.joint_continuous Finset.univ).comp hx')
  have h1 := integral_slide (β := β) (a := a) (b := b) (s := s) (h := h) hc z
  refine Eq.trans ?_ h1
  exact integral_congr_ae (ae_of_all _ fun ω => congrArg (G (slide z ω) * ·) (hj ω))

/-- The reading of a prediction does not depend on the site. -/
theorem integral_post_slide (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hG : Continuous G) (hφ : Continuous φ) (z : DyadicTorus k) :
    ∫ x, evidence (lattice β a b k s h) (reading hab s h) Finset.univ x *
        φ (post (lattice β a b k s h) (reading hab s h) Finset.univ (fun ω => G (slide z ω)) x)
          ∂(Measure.pi fun _ : DyadicTorus k => outcomeLaw a b p) =
      ∫ x, evidence (lattice β a b k s h) (reading hab s h) Finset.univ x *
        φ (post (lattice β a b k s h) (reading hab s h) Finset.univ G x)
          ∂(Measure.pi fun _ : DyadicTorus k => outcomeLaw a b p) := by
  have := outcome_probability (a := a) (b := b) hp hp1
  have hf := kernel_reading (T := DyadicTorus k) hab hs hs1 hh hh1 hp hp1
  let Ψ : (DyadicTorus k → Outcome a b) → ℝ := fun x =>
    evidence (lattice β a b k s h) (reading hab s h) Finset.univ x *
      φ (post (lattice β a b k s h) (reading hab s h) Finset.univ G x)
  have hΨ : Continuous Ψ := hf.evidence_continuous.mul (hφ.comp (hf.post_continuous hG))
  have he (x : DyadicTorus k → Outcome a b) :
      evidence (lattice β a b k s h) (reading hab s h) Finset.univ x =
        evidence (lattice β a b k s h) (reading hab s h) Finset.univ (slide z x) :=
    moment_slide hab hs hs1 hh hh1 (continuous_const (y := (1 : ℝ))) z x
  have : BorelSpace (DyadicTorus k → Outcome a b) := Pi.borelSpace
  have h1 := slide_preserving (outcomeLaw a b p) z
  have h2 := integral_map (μ := Measure.pi fun _ : DyadicTorus k => outcomeLaw a b p)
    h1.measurable.aemeasurable (f := Ψ) hΨ.aestronglyMeasurable
  rw [h1.map_eq] at h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h2.symm
  simp only [Ψ, post, moment_slide hab hs hs1 hh hh1 hG z x, he x]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
