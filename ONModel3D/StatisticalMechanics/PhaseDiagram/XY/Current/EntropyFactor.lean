module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyKernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyReference

/-! Normalize a product of local weights on each exterior fibre. The
argument also covers fibres of zero mass, so no conditional probabilities
need to be divided by the exterior marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  {n : ℕ} {S Λ U : Finset Site} {β : ℝ}

private theorem atom_of_fibre {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Countable Y] (Q : Measure (X × Y)) [IsFiniteMeasure Q] (x : X)
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (a : ℝ)
    (h : ∀ y, Q.real {(x,y)} = a * ρ.real {y}) (y : Y) :
    Q {(x,y)} = Q.fst {x} * ρ {y} := by
  have he : Q.fst.real {x} = a := by
    rw [measureReal_def,Measure.fst_apply (measurableSet_singleton x),
      measure_preimage_fst_singleton_eq_tsum,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    change ∑' t, Q.real {(x,t)} = a
    simp_rw [h]
    exact ((hasSum_real_atom ρ).mul_left a).tsum_eq.trans (mul_one a)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  change Q.real {(x,y)} = Q.fst.real {x} * ρ.real {y}
  rw [he,h]

theorem localKernel_factor (hβ : 0 < β) (Q : Measure (X × (Fin n → Region S S)))
    [IsFiniteMeasure Q] (g : Fin n → X → Interface S)
    (h : ∀ x, ∃ a : ℝ, ∀ y, Q.real {(x,y)} = a * ∏ i, localWeight β (g i x) (y i))
    (x : X) (y : Fin n → Region S S) :
    Q {(x,y)} = Q.fst {x} * ∏ i, localKernel hβ S (g i x) {y i} := by
  let ρ := Measure.pi fun i => localKernel hβ S (g i x)
  have hp (t : Fin n → Region S S) : ρ {t} = ∏ i, localKernel hβ S (g i x) {t i} :=
    Measure.pi_singleton _ _
  obtain ⟨a,ha⟩ := h x
  rw [← hp]
  refine atom_of_fibre Q x ρ (a * ∏ i, localPartition β (g i x)) ?_ y
  intro t
  rw [ha,measureReal_def,hp,ENNReal.toReal_prod]
  simp only [localWeight_eq_kernel hβ,Finset.prod_mul_distrib,measureReal_def,mul_assoc]

/-- Once the unnormalized region weight factors over disjoint interiors,
the reference law has the product conditional kernel on those interiors. -/
theorem referenceLaw_factor (hβ : 0 < β) (h : incidentBonds U ⊆ internalBonds Λ)
    (d : Region Λ U ≃ X × (Fin n → Region S S)) (g : Fin n → X → Interface S)
    (hf : ∀ x, ∃ a : ℝ, ∀ y, regionWeight β h (d.symm (x,y)) =
      a * ∏ i, localWeight β (g i x) (y i))
    (x : X) (y : Fin n → Region S S) :
    (referenceLaw hβ.le h).toMeasure.map d {(x,y)} =
      ((referenceLaw hβ.le h).toMeasure.map d).fst {x} * ∏ i, localKernel hβ S (g i x) {y i} := by
  refine localKernel_factor hβ _ g ?_ x y
  intro w
  obtain ⟨a,ha⟩ := hf w
  refine ⟨a / fixedPartition β Λ U ^ 2,?_⟩
  intro t
  have hp : d ⁻¹' {(w,t)} = {d.symm (w,t)} := by
    ext z
    exact d.eq_symm_apply.symm
  rw [measureReal_def,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),hp]
  change (referenceLaw hβ.le h).toMeasure.real {d.symm (w,t)} = _
  rw [referenceLaw_singleton,ha,div_mul_eq_mul_div]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
