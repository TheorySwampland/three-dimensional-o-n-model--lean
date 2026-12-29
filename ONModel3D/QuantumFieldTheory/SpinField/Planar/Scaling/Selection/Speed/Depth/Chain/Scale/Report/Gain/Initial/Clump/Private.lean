module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Tail

/-! Simultaneous cylinder observations on disjoint sets of private letters. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Finset ProbabilityTheory Reference UniqueCFT.Observation
open scoped Classical ENNReal

variable {Ω A ι : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem cylinder_biInter (I : Finset ι) (V : ι → Finset Site)
    (E : ∀ i, Set (↥(V i) → A)) :
    ∃ F : Set (↥(I.biUnion V) → A), MeasurableSet F ∧
      (⋂ i ∈ I, cylinder (α := fun _ : Site => A) (V i) (E i)) =
        cylinder (α := fun _ : Site => A) (I.biUnion V) F := by
  let sub (i : ↥I) := subset_biUnion_of_mem V i.property
  let F := ⋂ i : ↥I, (restrict₂ (π := fun _ : Site => A) (sub i)) ⁻¹' E i
  refine ⟨F, (Set.toFinite F).measurableSet, ?_⟩
  ext y
  simp only [F, cylinder, Set.mem_iInter, Set.mem_preimage]
  exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩

private theorem given_product (U : Reference.Sensor Ω A) (σ : Ω)
    (I : Finset ι) (V : ι → Finset Site) (E : ∀ i, Set (↥(V i) → A))
    (hdis : Set.PairwiseDisjoint (I : Set ι) V) :
    U.given σ (⋂ i ∈ I, cylinder (V i) (E i)) =
      ∏ i ∈ I, U.given σ (cylinder (V i) (E i)) := by
  have hbase (i : Site) : IsProbabilityMeasure (finiteLaw (U.read σ i).mass) :=
    finiteLaw_probability (fun a => ((U.read σ i).positive a).le) (U.read σ i).total
  have hind : iIndepFun (fun i (y : Site → A) => y i) (U.given σ) :=
    iIndepFun_infinitePi (P := fun i => finiteLaw (U.read σ i).mass)
      (X := fun _ => id) (fun _ => measurable_id)
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have hdis' : Set.PairwiseDisjoint (J : Set ι) V := fun _ hx _ hy hxy =>
      hdis (mem_insert_of_mem hx) (mem_insert_of_mem hy) hxy
    have hsep : Disjoint (V i) (J.biUnion V) := Finset.disjoint_left.mpr fun x hx hx' => by
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx'
      have hne : i ≠ j := fun e => hi (e ▸ hj)
      exact Finset.disjoint_left.mp (hdis (mem_insert_self i J) (mem_insert_of_mem hj) hne) hx hxj
    obtain ⟨F, hF, hrest⟩ := cylinder_biInter J V E
    have hins : (⋂ j ∈ insert i J, cylinder (α := fun _ : Site => A) (V j) (E j)) =
        cylinder (α := fun _ : Site => A) (V i) (E i) ∩
          ⋂ j ∈ J, cylinder (α := fun _ : Site => A) (V j) (E j) := by
      ext y
      simp only [Set.mem_iInter, Set.mem_inter_iff, mem_insert]
      refine ⟨fun h => ⟨h _ (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩, ?_⟩
      rintro ⟨h₁, h₂⟩ j (rfl | hj)
      · exact h₁
      · exact h₂ j hj
    rw [hins, prod_insert hi, ← ih hdis', hrest]
    have hind' := hind.indepFun_finset (V i) (J.biUnion V) hsep (fun j => measurable_pi_apply j)
    exact hind'.measure_inter_preimage_eq_mul _ _ (Set.toFinite (E i)).measurableSet hF

/-- Conditional probability of one local letter event on a fixed spin sample. -/
def localMass (U : Reference.Sensor Ω A) (V : Finset Site)
    (E : Set (↥V → A)) (σ : Ω) : ℝ :=
  (U.given σ).real (cylinder V E)

omit [MeasurableSingletonClass A] in
theorem localMass_unit (U : Reference.Sensor Ω A) (V : Finset Site)
    (E : Set (↥V → A)) (σ : Ω) : localMass U V E σ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  simpa [localMass, Measure.real_def] using
    (measureReal_mono (μ := U.given σ) (Set.subset_univ (cylinder V E)) (measure_ne_top _ _))

private theorem measurable_cylinder (V : Finset Site) (E : Set (↥V → A)) :
    MeasurableSet (cylinder (α := fun _ : Site => A) V E) :=
  (Set.toFinite E).measurableSet.preimage (measurable_restrict V)

theorem localMass_measurable (U : Reference.Sensor Ω A) (V : Finset Site)
    (E : Set (↥V → A)) : Measurable (localMass U V E) :=
  ((Measure.measurable_coe (measurable_cylinder V E)).comp U.measurable_given).ennreal_toReal

/-- Integrate only the true angles after separating the private letters. -/
theorem draw_product (U : Reference.Sensor Ω A) (ν : ProbabilityMeasure Ω)
    (I : Finset ι) (V : ι → Finset Site) (E : ∀ i, Set (↥(V i) → A))
    (hdis : Set.PairwiseDisjoint (I : Set ι) V) :
    (U.draw ν).toMeasure.real (⋂ i ∈ I, cylinder (V i) (E i)) =
      ∫ σ, ∏ i ∈ I, localMass U (V i) (E i) σ ∂ν.toMeasure := by
  have hmeas : MeasurableSet (⋂ i ∈ I, cylinder (α := fun _ : Site => A) (V i) (E i)) :=
    I.finite_toSet.measurableSet_biInter (fun i _ => measurable_cylinder (V i) (E i))
  rw [Measure.real_def, Reference.Sensor.draw_apply U ν hmeas]
  simp_rw [given_product U _ I V E hdis]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    apply lintegral_congr
    intro σ
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (localMass_unit U (V i) (E i) σ).1)]
    exact prod_congr rfl fun i _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  · exact ae_of_all _ fun σ => prod_nonneg fun i _ => (localMass_unit U (V i) (E i) σ).1
  · exact (Finset.measurable_prod _ fun i _ => localMass_measurable U (V i) (E i)).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
