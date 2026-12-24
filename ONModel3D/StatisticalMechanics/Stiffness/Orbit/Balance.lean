module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Fold
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Cocycle

/-! Local rotations of a homogeneous phase. The full law is invariant with the
exponential of the energy change as density. Given the spins of one lattice
plane, this density is the square of the conditional mean over one side, and
readings of this side are balanced, continuity/orbit-score.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator flow flow_apply difference exchange)
open Markov (level lower upper mirror reindex given given_mul given_mirror mirror_preserving
  stronglyMeasurable_of_dependsOn mirror_measurable)
open CenterPlane (observed observed_le observed_mono measurable_observed dependsOn_of_observed)
open scoped InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {B : Generator N}
  {a : Site →₀ ℝ} {F D : SpinConfiguration N → ℝ}


/-- The energy which changes under a local rotation. -/
def fullEnergy (N : ℕ+) (β : ℝ) (a : Site →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  β * exchange N a σ

theorem continuous_fullEnergy (β : ℝ) (a : Site →₀ ℝ) : Continuous (fullEnergy N β a) :=
  continuous_const.mul (exchange N a).continuous

theorem fullEnergy_apply (B : Generator N) (β : ℝ) (a : Site →₀ ℝ) (σ : SpinConfiguration N) :
    fullEnergy N β a σ = β * ∑ e ∈ incidentBonds a.support, bondRead B 0 e σ := by
  rw [fullEnergy, exchange, PhaseDiagram.Pressure.energy_apply]
  rfl

/-- Invariance of a Gibbs law under a local rotation, for measurable functions. -/
theorem integral_rotation (hg : IsGibbsState β ν) (B : Generator N) (a : Site →₀ ℝ) (t : ℝ)
    (hF : Measurable F) :
    ∫ σ, F ((rotation B a).move t σ) * Real.exp (fullEnergy N β a ((rotation B a).move t σ) -
      fullEnergy N β a σ) ∂ν.toMeasure = ∫ σ, F σ ∂ν.toMeasure := by
  have hT := (rotation B a).continuous_right t
  have hU := continuous_fullEnergy (N := N) β a
  have hd : Continuous fun σ => Real.exp (fullEnergy N β a ((rotation B a).move t σ) -
      fullEnergy N β a σ) := ((hU.comp hT).sub hU).rexp
  have hdm : Measurable fun σ => ENNReal.ofReal (Real.exp (fullEnergy N β a
      ((rotation B a).move t σ) - fullEnergy N β a σ)) := hd.measurable.ennreal_ofReal
  let μ := (ν.toMeasure.withDensity fun σ => ENNReal.ofReal (Real.exp (fullEnergy N β a
    ((rotation B a).move t σ) - fullEnergy N β a σ))).map ((rotation B a).move t)
  have hfin : IsFiniteMeasure (ν.toMeasure.withDensity fun σ => ENNReal.ofReal (Real.exp
      (fullEnergy N β a ((rotation B a).move t σ) - fullEnergy N β a σ))) :=
    isFiniteMeasure_withDensity_ofReal (Turn.integrable_continuous hd).2
  have key {G : SpinConfiguration N → ℝ} (hG : Measurable G) : ∫ σ, G σ ∂μ =
      ∫ σ, G ((rotation B a).move t σ) * Real.exp (fullEnergy N β a ((rotation B a).move t σ) -
        fullEnergy N β a σ) ∂ν.toMeasure := by
    rw [integral_map hT.measurable.aemeasurable hG.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hdm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
    ring
  have hμ : μ = ν.toMeasure := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
    rw [key G.continuous.measurable]
    have h1 := PhaseDiagram.Infrared.integral_twist hg a.support (fun x => B.rotation (t * a x))
      (fun x hx => by rw [Finsupp.notMem_support_iff.mp hx, mul_zero, B.rotation_zero]) G G.continuous
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)) h1
    simp only [fullEnergy, ← mul_sub]
    rfl
  rw [← key hF, hμ]

theorem measurable_rotation (B : Generator N) (a : Site →₀ ℝ) (U : Set Site) (t : ℝ) :
    Measurable[observed N U, observed N U] ((rotation B a).move t) := fun _ hE =>
  ⟨((rotation B a).continuous_right t).measurable hE.1, fun σ τ h => hE.2 _ _ fun x hx =>
    Subtype.ext (by
      change (flow B a t σ x).val = (flow B a t τ x).val
      rw [flow_apply, flow_apply, h x hx])⟩

theorem cond_given (U : Set Site) (hF : Continuous F) :
    cond (observed N U) ν.toMeasure F =ᵐ[ν.toMeasure] given ν U F :=
  (condExp_ae_eq_integral_condExpKernel (observed_le N U) (Turn.integrable_continuous hF)).symm

/-- Readings of the closed lower side are balanced, for mirror invariant angles
and a mirror invariant set of bonds. -/
theorem isBalanced_even (hβ : 0 < β) (hν : IsPhase β ν) (ha : ∀ x, a (mirror 0 0 x) = a x)
    {I : Finset LatticeBond} (hI : ∀ e ∈ I, mirrorBond e ∈ I)
    (hinc : incidentBonds a.support ⊆ I) (hD : Continuous D) (hDl : DependsOn D (lower 0 0)) :
    IsBalanced (observed N (level 0 0)) ν.toMeasure (rotation B a) (halfEnergy β I) D := by
  intro t F hF hb
  let T := (rotation B a).move t
  let θ := reindex (N := N) (mirror 0 0)
  let E := halfEnergy (N := N) β I
  have hT : Continuous T := (rotation B a).continuous_right t
  have hE : Continuous E := continuous_bondTotal B 0 I _
  let P (σ : SpinConfiguration N) := D (T σ) * Real.exp (E (T σ) - E σ)
  let Q (σ : SpinConfiguration N) := Real.exp (E (T σ) - E σ)
  have hQ : Continuous Q := ((hE.comp hT).sub hE).rexp
  have hP : Continuous P := (hD.comp hT).mul hQ
  have hEl := dependsOn_halfEnergy (N := N) β I
  have hQl : DependsOn Q (lower 0 0) := fun σ τ h => by
    change Real.exp (E (T σ) - E σ) = Real.exp (E (T τ) - E τ)
    rw [show E σ = E τ from hEl h,
      show E (T σ) = E (T τ) from dependsOn_move (B := B) (a := a) hEl t h]
  have hPl : DependsOn P (lower 0 0) := fun σ τ h =>
    congrArg₂ (· * ·) (dependsOn_move (B := B) (a := a) hDl t h) (hQl h)
  have hPm : StronglyMeasurable[observed N (lower 0 0)] P :=
    stronglyMeasurable_of_dependsOn (T := ⟨P, hP⟩) hPl
  have hQm : StronglyMeasurable[observed N (lower 0 0)] Q :=
    stronglyMeasurable_of_dependsOn (T := ⟨Q, hQ⟩) hQl
  have hQθ : Continuous fun σ => Q (θ σ) := hQ.comp θ.continuous
  have h1 := given_mul hβ hν (F := P) (G := fun σ => Q (θ σ)) (Turn.integrable_continuous hP) hPm
    (Turn.integrable_continuous hQθ) (mirror_measurable hQm)
    (Turn.integrable_continuous (hP.mul hQθ))
  have h2 := given_mirror hβ hν (i := 0) (c := 0) (F := Q) (Turn.integrable_continuous hQ)
  have h3 := cond_given (ν := ν) (level 0 0) hP
  have h4 := cond_given (ν := ν) (level 0 0) hQ
  have h5 := cond_given (ν := ν) (level 0 0) (hP.mul hQθ)
  have hFT : Measurable[observed N (level 0 0)] fun σ => F (T σ) :=
    hF.comp (measurable_rotation B a _ t)
  have hFb : ∃ c, ∀ σ, |F (T σ)| ≤ c := hb.imp fun c hc σ => hc _
  have hU (σ : SpinConfiguration N) : Real.exp (E (T σ) - E σ) * Q (θ σ) =
      Real.exp (fullEnergy N β a (T σ) - fullEnergy N β a σ) := by
    have h6 : θ (T σ) = T (θ σ) := move_mirror ha t σ
    change _ * Real.exp (E (T (θ σ)) - E (θ σ)) = _
    rw [← Real.exp_add, ← h6]
    congr 1
    have h7 := halfEnergy_add_mirror β hI (T σ)
    have h8 := halfEnergy_add_mirror β hI σ
    have h9 : fullEnergy N β a (T σ) - fullEnergy N β a σ =
        β * ∑ e ∈ I, ⟪(T σ e.1).val, (T σ (target e)).val⟫_ℝ -
          β * ∑ e ∈ I, ⟪(σ e.1).val, (σ (target e)).val⟫_ℝ := by
      have h10 := sum_change_eq (B := B) (a := a) (I := incidentBonds a.support) (J := I)
        (w := fun _ => β) (fun e he hn => absurd (hinc he) hn) (fun e _ hn => Or.inr (by
          rw [mem_incident, not_or] at hn
          exact ⟨Finsupp.notMem_support_iff.mp hn.1, Finsupp.notMem_support_iff.mp hn.2⟩)) t σ
      rw [fullEnergy_apply B, fullEnergy_apply B, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact h10
    rw [h9, ← h7, ← h8]
    change E (T σ) - E σ + (E (θ (T σ)) - E (θ σ)) = E (T σ) + E (θ (T σ)) - (E σ + E (θ σ))
    ring
  have hone (ω : SpinConfiguration N) : ctilt (observed N (level 0 0)) ν.toMeasure (rotation B a) E
      (fun _ => 1) t ω = cond (observed N (level 0 0)) ν.toMeasure Q ω := by
    rw [ctilt_eq]
    simp only [one_mul]
    rfl
  calc ∫ ω, F (T ω) * (ctilt (observed N (level 0 0)) ν.toMeasure (rotation B a) E D t ω *
        ctilt (observed N (level 0 0)) ν.toMeasure (rotation B a) E (fun _ => 1) t ω) ∂ν.toMeasure
      = ∫ ω, F (T ω) * cond (observed N (level 0 0)) ν.toMeasure (fun σ => P σ * Q (θ σ)) ω
          ∂ν.toMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [h1, h2, h3, h4, h5] with ω g1 g2 g3 g4 g5
        have g6 : cond (observed N (level 0 0)) ν.toMeasure (fun σ => P σ * Q (θ σ)) ω =
            given ν (level 0 0) (P * fun σ => Q (θ σ)) ω := g5
        change _ * (cond (observed N (level 0 0)) ν.toMeasure P ω * _) = _
        rw [hone, g3, g4, g6, g1, Pi.mul_apply, g2]
    _ = ∫ ω, F (T ω) * (P ω * Q (θ ω)) ∂ν.toMeasure :=
        integral_mul_cond (observed_le N _) hFT hFb (hP.mul hQθ)
    _ = ∫ ω, (F (T ω) * D (T ω)) * Real.exp (fullEnergy N β a (T ω) - fullEnergy N β a ω)
          ∂ν.toMeasure := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only
        rw [← hU]
        change F (T ω) * (D (T ω) * Real.exp (E (T ω) - E ω) * Q (θ ω)) = _
        ring
    _ = ∫ ω, F ω * D ω ∂ν.toMeasure :=
        integral_rotation hν.gibbs B a t (F := fun σ => F σ * D σ)
          ((hF.mono (observed_le N _) le_rfl).mul hD.measurable)

/-- Readings of the closed lower side are balanced for arbitrary angles. -/
theorem isBalanced_half (hβ : 0 < β) (hν : IsPhase β ν) {I : Finset LatticeBond}
    (hI : incidentBonds a.support ⊆ I) (hD : Continuous D) (hDl : DependsOn D (lower 0 0)) :
    IsBalanced (observed N (level 0 0)) ν.toMeasure (rotation B a) (halfEnergy β I) D := by
  classical
  let b := foldAngle a
  let K := I ∪ incidentBonds b.support
  let J := K ∪ K.image mirrorBond
  have hJ : ∀ e ∈ J, mirrorBond e ∈ J := fun e he => by
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      rw [mirrorBond_mirrorBond]
      exact Finset.mem_union_left _ hd
  have h1 := isBalanced_even (B := B) (D := D) hβ hν (foldAngle_mirror a) hJ
    (Finset.subset_union_right.trans Finset.subset_union_left) hD hDl
  have hEl := dependsOn_halfEnergy (N := N) β I
  have hch (t : ℝ) (σ : SpinConfiguration N) :
      halfEnergy β I ((rotation B a).move t σ) - halfEnergy β I σ =
        halfEnergy β J ((rotation B b).move t σ) - halfEnergy β J σ := by
    rw [move_foldAngle hEl, halfEnergy_change (B := B), halfEnergy_change (B := B)]
    refine sum_change_eq (fun e he hn => absurd (Finset.mem_union_left _ (Finset.mem_union_left _ he)) hn)
      (fun e _ hn => ?_) t σ
    by_cases hs : share e = 0
    · exact Or.inl (by rw [hs, mul_zero])
    · obtain ⟨hl, hl'⟩ := share_lower hs
      have h2 : e ∉ incidentBonds a.support := fun h => hn (hI h)
      rw [mem_incident, not_or] at h2
      refine Or.inr ⟨?_, ?_⟩
      · rw [foldAngle_apply, foldSite_lower hl]
        exact Finsupp.notMem_support_iff.mp h2.1
      · rw [foldAngle_apply, foldSite_lower hl']
        exact Finsupp.notMem_support_iff.mp h2.2
  have ht {G : SpinConfiguration N → ℝ} (hG : DependsOn G (lower 0 0)) (t : ℝ)
      (ω : SpinConfiguration N) :
      ctilt (observed N (level 0 0)) ν.toMeasure (rotation B a) (halfEnergy β I) G t ω =
        ctilt (observed N (level 0 0)) ν.toMeasure (rotation B b) (halfEnergy β J) G t ω := by
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    exact congrArg₂ (fun x y => x * Real.exp y) (move_foldAngle hG t σ) (hch t σ)
  intro t F hF hb
  have hFl : DependsOn F (lower 0 0) := (dependsOn_of_observed hF).mono fun _ hx => le_of_eq hx
  rw [← h1 t F hF hb]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [ht hDl, ht (fun _ _ _ => rfl), move_foldAngle hFl]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
