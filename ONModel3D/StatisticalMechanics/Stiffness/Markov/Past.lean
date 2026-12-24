module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Level

/-! Given all layers up to one plane, the conditional mean of the next layer
reads only that plane. The approximating conditional means live on finite
strips of the plane, uniformly in the root of the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory
open LayerChain CenterPlane
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)} {k : Fin 3}
  {F H : C(SpinConfiguration N,ℝ)}

theorem integrable (F : C(SpinConfiguration N,ℝ)) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    Integrable F ν.toMeasure :=
  F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem abs_integral_mul_le (F G : C(SpinConfiguration N,ℝ))
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    |∫ σ, F σ * G σ ∂ν.toMeasure| ≤ ‖F‖ * ∫ σ, |G σ| ∂ν.toMeasure := by
  rw [← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable (|G|) ν).const_mul _) (.of_forall fun σ => ?_)
  rw [norm_mul,Real.norm_eq_abs (G σ)]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm σ) (abs_nonneg _)

theorem strip_subset {x : Site} {m n : ℕ} (hx : x ∈ box n) (hm : m ≤ n) (h : ℤ) :
    strip k m 0 h ⊆ strip k (2*n+1) x h := by
  rintro z ⟨hz,hb⟩
  refine ⟨hz,(PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun j => ?_⟩
  have h₁ := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hx j
  have h₂ := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hb j
  simp only [Pi.add_apply,Pi.zero_apply,zero_add] at h₂ ⊢
  omega

/-- The plane is read through one fixed strip, with an error independent of the root. -/
private theorem root_error (h : Determined β μ) (hF : DependsOn (⇑F) {y : Site | y k ≤ 0})
    {ε : ℝ} (hε : 0 < ε) (hH : OnLevel k 1 H) : ∃ A : C(SpinConfiguration N,ℝ),
      (∫ σ, |A σ - (μ.toMeasure[⇑H | observed N (plane k)]) σ| ∂μ.toMeasure) ≤ ε ∧
      |∫ σ, F σ * (H σ - A σ) ∂μ.toMeasure| ≤ ‖F‖ * (2*ε) := by
  obtain ⟨ρ,hz⟩ := exists_gibbs N 0
  let E := μ.toMeasure[⇑H | observed N (plane k)]
  have hE : Integrable E μ.toMeasure := integrable_condExp
  have hmono : Monotone fun n => observed N (plane k ∩ (box n : Set Site)) := fun _ _ hab =>
    observed_mono fun _ hy => ⟨hy.1,monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ hab hy.2⟩
  let κ := μ.toMeasure
  have hc : ∀ᶠ n in atTop, ∀ U : MeasurableSpace (SpinConfiguration N),
      observed N (plane k ∩ (box n : Set Site)) ≤ U → U ≤ observed N (plane k) →
        (∫ σ, |(κ[⇑H | U]) σ - E σ| ∂κ) ≤ ε := by
    unfold E κ
    rw [← iSup_observed N (plane k)]
    exact eventually_condExp_close hmono (fun _ => observed_le _ _) (integrable H μ) hε
  have hroot : ∀ᶠ n in atTop, ∀ x ∈ box n, ∀ A : C(SpinConfiguration N,ℝ),
      μ.toMeasure[⇑H | observed N (strip k (2*n+1) x 0)] =ᵐ[μ.toMeasure] A →
        (∫ σ, |A σ - E σ| ∂μ.toMeasure) ≤ ε := by
    filter_upwards [hc] with n hn x hx A hA
    refine Eq.trans_le (integral_congr_ae ?_) (hn (observed N (strip k (2*n+1) x 0))
      (observed_mono (plane_box_subset_strip k hx)) (observed_mono fun _ hy => hy.1))
    filter_upwards [hA] with σ hσ
    rw [hσ]
  obtain ⟨m,hm,hs⟩ := (hroot.and hH.eventually_strip).exists
  have h0 : (0 : Site) ∈ box m := (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => by simp
  obtain ⟨A,hdA,hA,-⟩ := root_step (F := F) k h.stationary h.gibbs hz h0 hF (hs 0 h0)
  refine ⟨A,hm 0 h0 A hA,?_⟩
  let G : C(SpinConfiguration N,ℝ) := F * (H - A)
  have hlim := ((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto μ).comp
    (h.tendsto_approximation k hz)
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [hroot,hH.eventually_strip,eventually_ge_atTop (2*m+1)] with n hn hsn hmn
  rw [Function.comp_apply,integral_rooted _ _ G.continuous,← sub_zero ((∑ x ∈ box n, _) / _)]
  refine abs_root_error fun x hx => ?_
  obtain ⟨B,hdB,hB,he⟩ := root_step (F := F) k h.stationary h.gibbs hz hx hF (hsn x hx)
  let ν := approximation k (2*n) h.stationary h.gibbs hz
  let S : C(SpinConfiguration N,SpinConfiguration N) := ⟨shift x,continuous_shift x⟩
  have hd : DependsOn (⇑(|B - A|)) (strip k (2*n+1) x 0) := by
    intro σ τ hr
    change |B σ - A σ| = |B τ - A τ|
    rw [hdB hr,hdA fun z hz => hr z (strip_subset hx hmn 0 hz)]
  have hr := integral_root k h.stationary h.gibbs hz hx hd
  have h₁ : (∫ σ, G (shift x σ) ∂ν.toMeasure) =
      ∫ σ, (F.comp S) σ * ((B-A).comp S) σ ∂ν.toMeasure := by
    have e₁ : ∀ C : C(SpinConfiguration N,ℝ), (∫ σ, F (shift x σ) * (C (shift x σ) - A (shift x σ))
        ∂ν.toMeasure) = (∫ σ, F (shift x σ) * C (shift x σ) ∂ν.toMeasure) -
          ∫ σ, F (shift x σ) * A (shift x σ) ∂ν.toMeasure := fun C => by
      simp only [mul_sub]
      exact integral_sub (integrable ((F*C).comp S) ν) (integrable ((F*A).comp S) ν)
    exact (e₁ H).trans ((congrArg (· - _) he).trans (e₁ B).symm)
  rw [sub_zero,h₁]
  refine (abs_integral_mul_le _ _ ν).trans ?_
  refine mul_le_mul ((ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun σ =>
    F.norm_coe_le_norm _) ?_ (integral_nonneg fun _ => abs_nonneg _) (norm_nonneg F)
  refine hr.trans_le ?_
  have hi (C : C(SpinConfiguration N,ℝ)) : Integrable (fun σ => |C σ - E σ|) μ.toMeasure :=
    ((integrable C μ).sub hE).abs
  refine (integral_mono (integrable (|B-A|) μ) ((hi B).add (hi A)) fun σ => ?_).trans ?_
  · change |B σ - A σ| ≤ |B σ - E σ| + |A σ - E σ|
    rw [abs_sub_comm (A σ)]
    exact abs_sub_le _ _ _
  · rw [integral_add' (hi B) (hi A),two_mul]
    exact add_le_add (hn x hx B hB) (hm 0 h0 A hA)

theorem integral_past (h : Determined β μ) (hF : DependsOn (⇑F) {y : Site | y k ≤ 0})
    (hH : OnLevel k 1 H) :
    (∫ σ, F σ * (H σ - (μ.toMeasure[⇑H | observed N (plane k)]) σ) ∂μ.toMeasure) = 0 := by
  let E := μ.toMeasure[⇑H | observed N (plane k)]
  have hE : Integrable E μ.toMeasure := integrable_condExp
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hp : 0 < 3*(‖F‖+1) := by positivity
  obtain ⟨A,hA,hr⟩ := root_error h hF (div_pos hε hp) hH
  have hb (Z : SpinConfiguration N → ℝ) (hZ : Integrable Z μ.toMeasure) :
      Integrable (fun σ => F σ * Z σ) μ.toMeasure :=
    hZ.bdd_mul F.continuous.aestronglyMeasurable (Eventually.of_forall F.norm_coe_le_norm)
  have he : (∫ σ, F σ * (H σ - E σ) ∂μ.toMeasure) = (∫ σ, F σ * (H σ - A σ) ∂μ.toMeasure) +
      ∫ σ, F σ * (A σ - E σ) ∂μ.toMeasure := by
    have h₁ : Integrable (fun σ => F σ * (H σ - A σ)) μ.toMeasure := hb _ (integrable (H-A) μ)
    have h₂ : Integrable (fun σ => F σ * (A σ - E σ)) μ.toMeasure :=
      hb _ ((integrable A μ).sub hE)
    rw [← integral_add h₁ h₂]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  have hq : |∫ σ, F σ * (A σ - E σ) ∂μ.toMeasure| ≤ ‖F‖ * (ε/(3*(‖F‖+1))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (norm_nonneg F))
    rw [← integral_const_mul,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((integrable A μ).sub hE).abs.const_mul _)
      (.of_forall fun σ => ?_)
    rw [norm_mul,Real.norm_eq_abs (A σ - E σ)]
    exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm σ) (abs_nonneg _)
  rw [he,zero_add]
  refine (abs_add_le _ _).trans ((add_le_add hr hq).trans ?_)
  have h₂ : ‖F‖ * (2 * (ε/(3*(‖F‖+1)))) + ‖F‖ * (ε/(3*(‖F‖+1))) = ε * (‖F‖/(‖F‖+1)) := by
    field_simp
    ring
  rw [h₂]
  exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
