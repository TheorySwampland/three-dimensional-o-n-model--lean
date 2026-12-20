module

public import ONModel3D.StatisticalMechanics.BondTransform
public import ONModel3D.StatisticalMechanics.Region
public import ONModel3D.StatisticalMechanics.Specification

/-! A single-site update separates one designated incident bond from all
remaining interactions. The exterior spin on that bond may be on either end
of the positively oriented lattice edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x y : Site} {U : Set Site} {b : Site × Fin 3}

/-- Apart from the specified edge to `x`, all incident bonds at `y` lie in
the observed region. No condition on bonds not incident at `y` is needed. -/
structure SingleExteriorBond (U : Set Site) (y x : Site) (b : Site × Fin 3) : Prop where
  inside : y ∈ U
  distinct : x ≠ y
  endpoints : (b.1 = y ∧ target b = x) ∨ (b.1 = x ∧ target b = y)
  other : ∀ e ∈ incidentBonds {y}, e ≠ b → e.1 ∈ U ∧ target e ∈ U

theorem SingleExteriorBond.incident (h : SingleExteriorBond U y x b) :
    b ∈ incidentBonds {y} := by
  rw [mem_incident, Finset.mem_singleton, Finset.mem_singleton]
  exact h.endpoints.imp And.left And.right

theorem SingleExteriorBond.mono (h : SingleExteriorBond U y x b)
    {V : Set Site} (hu : U ⊆ V) : SingleExteriorBond V y x b :=
  ⟨hu h.inside,h.distinct,h.endpoints,fun e he hn =>
    ⟨hu (h.other e he hn).1,hu (h.other e he hn).2⟩⟩

theorem SingleExteriorBond.all (h : SingleExteriorBond U y x b)
    (e) (he : e ∈ incidentBonds {y}) : e.1 ∈ insert x U ∧ target e ∈ insert x U := by
  by_cases hn : e = b
  · subst e
    rcases h.endpoints with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb,h.inside]
  · exact ⟨Set.mem_insert_of_mem _ (h.other e he hn).1,Set.mem_insert_of_mem _ (h.other e he hn).2⟩

def remainingWeight (N : ℕ+) (β : ℝ) (y : Site) (b : Site × Fin 3) :
    C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => Real.exp (β * ∑ e ∈ (incidentBonds {y}).erase b, ⟪(σ e.1).val,(σ (target e)).val⟫_ℝ),
    (continuous_const.mul (continuous_finsetSum _ fun e _ =>
      (continuous_subtypeVal.comp (continuous_apply e.1)).inner (𝕜 := ℝ)
        (continuous_subtypeVal.comp (continuous_apply (target e))))).rexp⟩

theorem remainingWeight_pos (β : ℝ) (y : Site) (b : Site × Fin 3) (σ : SpinConfiguration N) :
    0 < remainingWeight N β y b σ := Real.exp_pos _

theorem SingleExteriorBond.dependsOn_remaining (h : SingleExteriorBond U y x b) (β : ℝ) :
    DependsOn (remainingWeight N β y b) U := by
  intro σ τ he
  apply congrArg Real.exp
  apply congrArg (β * ·)
  apply Finset.sum_congr rfl
  intro e hi
  obtain ⟨hb,hm⟩ := Finset.mem_erase.mp hi
  obtain ⟨h1,h2⟩ := h.other e hm hb
  rw [he _ h1,he _ h2]

theorem integral_reference_singleton (y : Site) (F : Pattern N {y} → ℝ) :
    (∫ η, F η ∂reference N {y}) = ∫ s, F (fun _ => s) ∂sphereLaw N := by
  have h := measurePreserving_funUnique (sphereLaw N) ↥({y} : Finset Site)
  exact (h.symm.integral_comp' F).symm

theorem fill_singleton (y : Site) (σ : SpinConfiguration N) (s : Spin N) :
    fillRegion {y} σ (fun _ => s) = Function.update σ y s := by
  funext z
  by_cases hz : z = y
  · subst z
    simp [fillRegion]
  · simp [fillRegion,hz]

theorem SingleExteriorBond.factor (h : SingleExteriorBond U y x b)
    (β : ℝ) (σ : SpinConfiguration N) (s : Spin N) :
    weight β {y} (fun z => (σ z).val) (fun _ => s) =
      remainingWeight N β y b (Function.update σ y s) *
        Real.exp (β * ⟪s.val,(σ x).val⟫_ℝ) := by
  rw [weight_fill, fill_singleton]
  let τ := Function.update σ y s
  let f (e : Site × Fin 3) := ⟪(τ e.1).val,(τ (target e)).val⟫_ℝ
  have he : f b = ⟪s.val,(σ x).val⟫_ℝ := by
    rcases h.endpoints with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [f,τ,ha,hb,h.distinct]
    · simp [f,τ,ha,hb,h.distinct,real_inner_comm]
  change Real.exp (β * ∑ e ∈ incidentBonds {y}, f e) = _
  rw [← Finset.sum_erase_add _ f h.incident,he,mul_add,Real.exp_add]
  rfl

def sitePartition (N : ℕ+) (β : ℝ) (y : Site) : C(SpinConfiguration N,ℝ) := by
  let w := fun σ : SpinConfiguration N => weight β {y} (fun z => (σ z).val)
  have hw : Continuous w.uncurry :=
    continuous_weight_param (N := N) (Λ := {y}) (t := fun _ => β)
      (b := fun p : SpinConfiguration N × Pattern N {y} => fun z => (p.1 z).val)
      continuous_const (continuous_pi fun z => continuous_subtypeVal.comp
        ((continuous_apply z).comp continuous_fst)) continuous_snd
  refine ⟨fun σ => ∫ η, w σ η ∂reference N {y},?_⟩
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := reference N {y}) hw isCompact_univ

theorem sitePartition_pos (β : ℝ) (y : Site) (σ : SpinConfiguration N) :
    0 < sitePartition N β y σ := partition_pos β {y} (fun z => (σ z).val)

def invSitePartition (N : ℕ+) (β : ℝ) (y : Site) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => (sitePartition N β y σ)⁻¹,
    (sitePartition N β y).continuous.inv₀ fun σ => (sitePartition_pos _ _ σ).ne'⟩

theorem invSitePartition_nonneg (β : ℝ) (y : Site) (σ : SpinConfiguration N) :
    0 ≤ invSitePartition N β y σ := (inv_pos.mpr (sitePartition_pos _ _ σ)).le
/-- Unnormalized conditional average, continuous in the exterior. -/
def siteNumerator (β : ℝ) (y : Site) (F : C(SpinConfiguration N,ℝ)) :
    C(SpinConfiguration N,ℝ) :=
  ⟨resample β {y} F,continuous_resample _ _ _⟩ * sitePartition N β y

theorem siteNumerator_apply (β : ℝ) (y : Site) (F : C(SpinConfiguration N,ℝ))
    (σ : SpinConfiguration N) :
    siteNumerator β y F σ = ∫ η, F (fillRegion {y} σ η) *
      weight β {y} (fun z => (σ z).val) η ∂reference N {y} := by
  change (_ / sitePartition N β y σ) * sitePartition N β y σ = _
  exact div_mul_cancel₀ _ (sitePartition_pos _ _ σ).ne'

theorem SingleExteriorBond.dependsOn_numerator (h : SingleExteriorBond U y x b)
    (β : ℝ) {F : C(SpinConfiguration N,ℝ)} (hf : DependsOn F (insert x U)) :
    DependsOn (siteNumerator β y F) (insert x (U \ {y})) := by
  intro σ τ he
  rw [siteNumerator_apply, siteNumerator_apply]
  apply integral_congr_ae
  filter_upwards with η
  have hi (z : Site) (hz : z ∈ insert x U) :
      fillRegion {y} σ η z = fillRegion {y} τ η z := by
    by_cases hy : z = y
    · subst z
      simp [fillRegion]
    rw [fillRegion,fillRegion,dite_eq_right (by simpa using hy),dite_eq_right (by simpa using hy)]
    exact he z (hz.imp_right fun hm => ⟨hm,hy⟩)
  rw [hf hi, weight_fill,weight_fill]
  congr 3
  apply Finset.sum_congr rfl
  intro e hm
  obtain ⟨hs,ht⟩ := h.all e hm
  unfold target at ht
  rw [hi _ hs,hi _ ht]

theorem integral_siteNumerator {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hμ : IsGibbsState β μ) (y : Site) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, siteNumerator β y F σ ∂reweight μ.toMeasure (invSitePartition N β y)) =
      ∫ σ, F σ ∂μ.toMeasure := by
  rw [integral_reweight (invSitePartition_nonneg _ _),
    integral_update_of_gibbs hμ {y} (F.continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with σ
  rw [integral_updateLaw]
  change resample β {y} F σ * sitePartition N β y σ * (sitePartition N β y σ)⁻¹ = _
  rw [mul_assoc,mul_inv_cancel₀ (sitePartition_pos _ _ σ).ne',mul_one]

/-- A test using only the old region. Its denominator cancels every bond
at the integration site except the one leading to the new site. -/
def bondTest (β : ℝ) (y : Site) (b : Site × Fin 3) (G : C(SpinConfiguration N,ℝ))
    (f : C(Spin N,ℝ)) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => G σ * f (σ y) / remainingWeight N β y b σ,
    (G.continuous.mul (f.continuous.comp (continuous_apply y))).div
      (remainingWeight N β y b).continuous fun σ => (remainingWeight_pos _ _ _ σ).ne'⟩

theorem SingleExteriorBond.dependsOn_bondTest (h : SingleExteriorBond U y x b)
    (β : ℝ) {G : C(SpinConfiguration N,ℝ)} (hg : DependsOn G (U \ {y})) (f : C(Spin N,ℝ)) :
    DependsOn (bondTest β y b G f) U := by
  intro σ τ he
  have he' := hg.mono Set.sdiff_subset he
  simp only [bondTest,ContinuousMap.coe_mk,he',he _ h.inside,h.dependsOn_remaining β he]

theorem SingleExteriorBond.bondTest_identity (h : SingleExteriorBond U y x b)
    (β : ℝ) {G : C(SpinConfiguration N,ℝ)} (hg : DependsOn G (U \ {y})) (f : C(Spin N,ℝ))
    (σ : SpinConfiguration N) :
    siteNumerator β y (bondTest β y b G f) σ = G σ * bondTransform N β f (σ x) := by
  rw [siteNumerator_apply,integral_reference_singleton,bondTransform_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have he : G (Function.update σ y s) = G σ :=
    hg fun i hi => Function.update_of_ne hi.2 _ _
  rw [fill_singleton, h.factor]
  simp only [bondTest,ContinuousMap.coe_mk,he,Function.update_self]
  rw [← mul_assoc,div_mul_cancel₀ _ (remainingWeight_pos _ _ _ _).ne',mul_assoc]


end QFTModel.ONModel3D.StatisticalMechanics
end
